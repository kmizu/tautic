package main

import (
	"fmt"
	"os"
	"strconv"
)

func size() int64 {
	n, err := strconv.ParseInt(os.Args[1], 10, 64)
	if err != nil {
		panic(err)
	}
	return n
}
func random(x int64) int64 { return (x*1103515245 + 12345) % 2147483648 }

type node struct {
	value int64
	next  *node
}

func split(xs *node) (a, b *node) {
	for xs != nil {
		next := xs.next
		xs.next = b
		a, b = xs, a
		xs = next
	}
	return a, b
}

func merge(xs, ys *node) *node {
	var head *node
	last := &head
	for xs != nil && ys != nil {
		if xs.value <= ys.value {
			*last, xs = xs, xs.next
		} else {
			*last, ys = ys, ys.next
		}
		last = &(*last).next
	}
	if xs != nil {
		*last = xs
	} else {
		*last = ys
	}
	return head
}

func sort(xs *node) *node {
	if xs == nil || xs.next == nil {
		return xs
	}
	a, b := split(xs)
	return merge(sort(a), sort(b))
}

func main() {
	var list *node
	x := int64(42)
	for n := size(); n > 0; n-- {
		list = &node{x, list}
		x = random(x)
	}
	h := int64(0)
	for p := sort(list); p != nil; p = p.next {
		h = (h*31 + p.value) % 1000000007
	}
	fmt.Println(h)
}
