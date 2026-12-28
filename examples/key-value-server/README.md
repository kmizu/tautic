# Key-value server

A server that keeps texts, lists and tables under names, in memory and in a file. Clients of Redis can talk to it, because it speaks the same protocol.

```bash
tautic compile examples/key-value-server -o key-value-server
./key-value-server values.log 6379
```

```bash
redis-cli SET greeting hello EX 60
redis-cli RPUSH queue first second
redis-cli LRANGE queue 0 -1
```

The [installer](../../docs/GETTING_STARTED.md) puts a copy of this folder at `~/.tautic/versions/<version>/examples/key-value-server`. `tautic compile` needs clang, and `tautic toolchain install` downloads it. `tautic run examples/key-value-server -- values.log 6379` starts the server without a compiler.

The server accepts only programs on the same computer, and has no passwords.

## Commands

| For | Commands |
| --- | --- |
| Texts and numbers | `GET`, `SET` with `EX`, `PX`, `PXAT`, `NX` and `XX`, `MGET`, `MSET`, `APPEND`, `INCR`, `DECR`, `INCRBY` |
| Lists | `LPUSH`, `RPUSH`, `LPOP`, `RPOP`, `LLEN`, `LRANGE` |
| Tables | `HSET`, `HGET`, `HGETALL` |
| Times | `EXPIRE`, `PEXPIREAT`, `TTL`, `PTTL` |
| Everything | `DEL`, `EXISTS`, `DBSIZE`, `FLUSHALL`, `PING` |

## How it keeps the data

The server writes each change to the log before it answers, so killing it loses nothing that a client saw confirmed. Once a second it waits until the log is on the disk. If the whole computer fails, at most about the last second is lost.

At the start, the server runs the commands of the log and writes a shorter log with the same result. It replaces the old one in a single step. Half a command at the end of the log, left by a crash, is ignored.

## Files

| File | Purpose |
| --- | --- |
| [Protocol.taut](https://github.com/tautic-lang/tautic/blob/0e6dba4891c230465b379fbc32d4699cf4018707/src/Protocol.taut) | Reads commands and writes replies |
| [Store.taut](https://github.com/tautic-lang/tautic/blob/0e6dba4891c230465b379fbc32d4699cf4018707/src/Store.taut) | The commands, times and the content of the log, without input and output |
| [Main.taut](https://github.com/tautic-lang/tautic/blob/0e6dba4891c230465b379fbc32d4699cf4018707/src/Main.taut) | Connections, the file and the start |

[A test](https://github.com/tautic-lang/tautic/blob/0e6dba4891c230465b379fbc32d4699cf4018707/src/test/scala/tautic/backend/KeyValueSuite.scala) runs the program with real connections, kills it and starts it again.

## Limits

- Names of values and fields must be UTF-8. The values can be any bytes.
- All data has to fit in memory. The log gets shorter only at the start.
- Integers have no upper limit, while Redis stops at 64 bits.
