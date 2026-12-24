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
func steps(n int64) int64 {
	count := int64(0)
	for ; n != 1; count++ {
		if n%2 == 0 {
			n /= 2
		} else {
			n = 3*n + 1
		}
	}
	return count
}

func main() {
	limit := size()
	best, most := int64(0), int64(0)
	for n := int64(1); n < limit; n++ {
		if count := steps(n); count > most {
			best, most = n, count
		}
	}
	fmt.Println(best*1000 + most)
}
