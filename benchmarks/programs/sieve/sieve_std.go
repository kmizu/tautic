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
func main() {
	width := int64(1) << size()
	composite := make([]bool, width)
	for p := int64(2); p*p < width; p++ {
		if !composite[p] {
			for i := p * p; i < width; i += p {
				composite[i] = true
			}
		}
	}
	count := -2
	for _, c := range composite {
		if !c {
			count++
		}
	}
	fmt.Println(count)
}
