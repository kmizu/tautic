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
	left  *node
	key   int64
	right *node
}

func insert(t **node, x int64) {
	for *t != nil {
		if n := *t; x < n.key {
			t = &n.left
		} else if n.key < x {
			t = &n.right
		} else {
			return
		}
	}
	*t = &node{key: x}
}

func contains(t *node, x int64) bool {
	for t != nil {
		if x < t.key {
			t = t.left
		} else if t.key < x {
			t = t.right
		} else {
			return true
		}
	}
	return false
}

func main() {
	var tree *node
	n, x, found := size(), int64(42), 0
	for i := int64(0); i < n; i++ {
		insert(&tree, x/1024)
		x = random(x)
	}
	for i := int64(0); i <= n; i++ {
		if contains(tree, i) {
			found++
		}
	}
	fmt.Println(found)
}
