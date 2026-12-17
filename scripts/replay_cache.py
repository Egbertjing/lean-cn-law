"""Local receipts shared by T01 and Lean replay. The caller owns the batch transaction."""
from hashlib import sha256
import json
import sqlite3


def cache(path):
    db = sqlite3.connect(path)
    db.execute("""CREATE TABLE IF NOT EXISTS replay_v1 (
        task TEXT PRIMARY KEY, origin TEXT NOT NULL, result TEXT NOT NULL, checksum TEXT NOT NULL
    )""")
    return db


def checksum(task, origin, result):
    return sha256(json.dumps([task, origin, result], separators=(",", ":")).encode()).hexdigest()


def resolve(db, task, origin, compute):
    """Cache only completed computations. A null connection bypasses reads and writes."""
    if db is None:
        return origin, compute(), "run"
    row = db.execute("SELECT origin, result, checksum FROM replay_v1 WHERE task=?", (task,)).fetchone()
    if row is not None:
        origin, result, signature = row
        if signature != checksum(task, origin, result):
            raise ValueError(f"corrupt cached receipt for {task}")
        return origin, result, "reuse"
    result = compute()
    db.execute("INSERT INTO replay_v1 VALUES (?, ?, ?, ?)",
               (task, origin, result, checksum(task, origin, result)))
    return origin, result, "run"
