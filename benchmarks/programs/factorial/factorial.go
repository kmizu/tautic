package main

import (
	"fmt"
	"math/big"
	"os"
	"strconv"
)

func main() {
	n, err := strconv.ParseInt(os.Args[1], 10, 64)
	if err != nil {
		panic(err)
	}
	acc := big.NewInt(1)
	for k := int64(1); k <= n; k++ {
		acc.Mul(acc, big.NewInt(k))
	}
	s := acc.String()
	total := 0
	for _, c := range s[:200] {
		total += int(c - '0')
	}
	fmt.Println(len(s), total)
}
