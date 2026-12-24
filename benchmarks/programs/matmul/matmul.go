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
	value int64
	next  *node
}

type rows struct {
	row  *node
	next *rows
}

func matrix(n, k int64) *rows {
	var m *rows
	for i := n - 1; i >= 0; i-- {
		var row *node
		for j := n - 1; j >= 0; j-- {
			row = &node{(i*k + j) % 100, row}
		}
		m = &rows{row, m}
	}
	return m
}

func transpose(n int64, m *rows) *rows {
	var result *rows
	end := &result
	for ; n > 0; n-- {
		var column *node
		last := &column
		for r := m; r != nil; r = r.next {
			*last = &node{value: r.row.value}
			last = &(*last).next
			r.row = r.row.next
		}
		*end = &rows{row: column}
		end = &(*end).next
	}
	return result
}

func dot(xs, ys *node) int64 {
	sum := int64(0)
	for ; xs != nil && ys != nil; xs, ys = xs.next, ys.next {
		sum += xs.value * ys.value
	}
	return sum
}

func main() {
	n, h := size(), int64(0)
	columns := transpose(n, matrix(n, 13))
	for a := matrix(n, 7); a != nil; a = a.next {
		for c := columns; c != nil; c = c.next {
			h = (h*31 + dot(a.row, c.row)) % 1000000007
		}
	}
	fmt.Println(h)
}
