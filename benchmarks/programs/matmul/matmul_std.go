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
func matrix(n, k int64) [][]int64 {
	m := make([][]int64, n)
	for i := range m {
		m[i] = make([]int64, n)
		for j := range m[i] {
			m[i][j] = (int64(i)*k + int64(j)) % 100
		}
	}
	return m
}

func main() {
	n, h := size(), int64(0)
	a, b := matrix(n, 7), matrix(n, 13)
	column := make([]int64, n)
	c := matrix(n, 0)
	for j := range n {
		for i := range n {
			column[i] = b[i][j]
		}
		for i, row := range a {
			sum := int64(0)
			for k, x := range row {
				sum += x * column[k]
			}
			c[i][j] = sum
		}
	}
	for _, row := range c {
		for _, x := range row {
			h = (h*31 + x) % 1000000007
		}
	}
	fmt.Println(h)
}
