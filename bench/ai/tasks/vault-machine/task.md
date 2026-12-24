Write `Solution.taut` with a `machine Vault` that has

- the state `balance: BigInt`, which starts at 0, and `limit: BigInt`, which starts at 100
- the invariant that `balance` stays between 0 and `limit`
- the actions `deposit(amount: BigInt)` and `withdraw(amount: BigInt)`. An action with an amount that is not positive, or that would break the invariant, leaves the state unchanged.
