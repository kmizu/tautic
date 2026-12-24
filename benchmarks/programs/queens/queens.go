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

type node struct {
	column int64
	next   *node
}

func safe(column int64, placed *node) bool {
	for distance := int64(1); placed != nil; distance++ {
		c := placed.column
		if c == column || c == column+distance || c == column-distance {
			return false
		}
		placed = placed.next
	}
	return true
}

func solve(row, n int64, placed *node) int64 {
	if row == n {
		return 1
	}
	total := int64(0)
	for column := int64(0); column < n; column++ {
		if safe(column, placed) {
			total += solve(row+1, n, &node{column, placed})
		}
	}
	return total
}

func main() { fmt.Println(solve(0, size(), nil)) }
