package tautic.runtime

import scala.collection.immutable.{HashMap, Vector}

/** The dictionaries of Dict.taut and IntDict.taut in a JAR. A key keeps the position at which it was
  * added. A change makes a new map that shares most of its parts with the old one, because a
  * program that is not compiled with LLVM may still use the old one. */
final class OrderedMap[K, V] private (entries: HashMap[K, OrderedMap.Entry[V]], next: Long) {
  import OrderedMap.Entry

  def size: Int = entries.size
  def contains(key: K): Boolean = entries.contains(key)
  def get(key: K): Option[V] = entries.get(key).map(_.value)

  def put(key: K, value: V): OrderedMap[K, V] = update(key, value, _ => value)

  /** Applies `change` to the value for `key`, or stores `first` if there is none. */
  def update(key: K, first: V, change: V => V): OrderedMap[K, V] = entries.getOrElse(key, null) match {
    case null => new OrderedMap(entries.updated(key, new Entry(next, first)), next + 1)
    case old => new OrderedMap(entries.updated(key, new Entry(old.position, change(old.value))), next)
  }

  def remove(key: K): OrderedMap[K, V] = {
    val rest = entries.removed(key)
    if (rest eq entries) this else new OrderedMap(rest, next)
  }

  /** Combines the entries from the last to the first. */
  def foldRight[S](state: S)(step: (K, V, S) => S): S = sorted.foldRight(state) { case ((key, entry), rest) => step(key, entry.value, rest) }

  def foldLeft[S](state: S)(step: (S, K, V) => S): S = sorted.foldLeft(state) { case (before, (key, entry)) => step(before, key, entry.value) }

  private def sorted: Array[(K, Entry[V])] = {
    val sorted = entries.toArray[(K, Entry[V])]
    java.util.Arrays.sort(sorted, (a: (K, Entry[V]), b: (K, Entry[V])) => java.lang.Long.compare(a._2.position, b._2.position))
    sorted
  }
}

object OrderedMap {
  private final class Entry[V](val position: Long, val value: V)

  def empty[K, V]: OrderedMap[K, V] = new OrderedMap(HashMap.empty, 0)

  /** The merge sort of Array.taut. It asks `before` the same questions, so both agree for every
    * `before`, even one that is not an order. */
  def sort[A](items: Vector[A], before: (A, A) => Boolean): Vector[A] = {
    val all = items.toArray[Any]
    val first = new Array[Any](all.length / 2)
    def loop(from: Int, until: Int): Unit = if (until - from >= 2) {
      val half = (until - from) / 2
      loop(from, from + half)
      loop(from + half, until)
      System.arraycopy(all, from, first, 0, half)
      var (i, j, k) = (0, from + half, from)
      while (i < half && j < until) {
        if (before(all(j).asInstanceOf[A], first(i).asInstanceOf[A])) { all(k) = all(j); j += 1 }
        else { all(k) = first(i); i += 1 }
        k += 1
      }
      System.arraycopy(first, i, all, k, half - i)
    }
    loop(0, all.length)
    all.toVector.asInstanceOf[Vector[A]]
  }
}
