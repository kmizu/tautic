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

type node struct{ left, right *node }

func build(depth int64) *node {
	if depth == 0 {
		return &node{}
	}
	return &node{build(depth - 1), build(depth - 1)}
}

func (t *node) nodes() int64 {
	if t == nil {
		return 0
	}
	return t.left.nodes() + t.right.nodes() + 1
}

func main() {
	max, total := size(), int64(0)
	long := build(max)
	for depth := int64(4); depth <= max; depth += 4 {
		for i := int64(0); i < 1<<(max-depth+4); i++ {
			total += build(depth).nodes()
		}
	}
	fmt.Println(total + long.nodes())
}
