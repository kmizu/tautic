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
func round(n, k int64) int64 {
	sum := int64(0)
	for x := int64(1); x <= n; x++ {
		if y := x*x + k; y%3 == 0 {
			sum += y / 3
		}
	}
	return sum
}

func main() {
	n, total := size(), int64(0)
	for k := int64(10); k > 0; k-- {
		total += round(n, k)
	}
	fmt.Println(total)
}
