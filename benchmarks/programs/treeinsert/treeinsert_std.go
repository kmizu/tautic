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

func main() {
	set := map[int64]struct{}{}
	n, x, found := size(), int64(42), 0
	for i := int64(0); i < n; i++ {
		set[x/1024] = struct{}{}
		x = random(x)
	}
	for i := int64(0); i <= n; i++ {
		if _, ok := set[i]; ok {
			found++
		}
	}
	fmt.Println(found)
}
