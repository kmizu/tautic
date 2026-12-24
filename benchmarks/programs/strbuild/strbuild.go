package main

import (
	"fmt"
	"os"
	"strconv"
	"strings"
)

func size() int64 {
	n, err := strconv.ParseInt(os.Args[1], 10, 64)
	if err != nil {
		panic(err)
	}
	return n
}
func main() {
	n, s := size(), ""
	for i := int64(0); i < n; i++ {
		s += strconv.FormatInt(i, 10) + ","
	}
	fmt.Println(len(s), len(strings.ReplaceAll(s, "9,", ";")))
}
