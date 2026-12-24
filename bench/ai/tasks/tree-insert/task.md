Write `Solution.taut` with a binary search tree of integers:

- `enum Search { case Leaf  case Node(left: Search, key: BigInt, right: Search) }`
- `def insert(t: Search, k: BigInt): Search`, which puts smaller keys to the left and all others to the right, so that duplicates are kept.
- `def count(t: Search): BigInt`, the number of keys.
- `property insertCount(t: Search, k: BigInt): count(insert(t, k)) === count(t) + 1z`, proved.
