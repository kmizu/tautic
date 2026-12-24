Write `Solution.taut` with

- `def clamp(low: BigInt, high: BigInt, x: BigInt): BigInt`, which returns `x` limited to the range from `low` to `high`.
- `property clampInRange(low: BigInt, high: BigInt, x: BigInt, h: low <= high): (low <= clamp(low, high, x)) and (clamp(low, high, x) <= high)`, proved.
