Write `Solution.taut` with these two theorems, proved:

- `property noWitness[A](p: A => Prop): (not (exists (x: A) => p(x))) => (forall (x: A) => not p(x))`
- `property swapQuantifiers[A, B](r: (A, B) => Prop): (exists (y: B) => forall (x: A) => r(x, y)) => (forall (x: A) => exists (y: B) => r(x, y))`
