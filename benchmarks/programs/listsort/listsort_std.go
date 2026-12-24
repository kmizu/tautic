package main

import (
	"fmt"
	"os"
	"slices"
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

func main() {
	var list []int64
	x := int64(42)
	for n := size(); n > 0; n-- {
		list = append(list, x)
		x = random(x)
	}
	slices.Sort(list)
	h := int64(0)
	for _, x := range list {
		h = (h*31 + x) % 1000000007
	}
	fmt.Println(h)
}
