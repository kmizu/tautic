Write `Solution.taut` with

- `def withdraw(balance: BigInt, amount: BigInt): BigInt`, with contracts. It requires `0z <= amount` first and `amount <= balance` second. It ensures that the result `left` satisfies `(0z <= left) and (left + amount === balance)`.
- `def tryWithdraw(balance: BigInt, amount: BigInt): Option[BigInt]` without a contract. It returns the new balance, or `None` when the amount is negative or above the balance.
