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

func transform(f func(int64) int64, xs *node) *node {
	var head *node
	last := &head
	for ; xs != nil; xs = xs.next {
		*last = &node{value: f(xs.value)}
		last = &(*last).next
	}
	return head
}

func filter(keep func(int64) bool, xs *node) *node {
	var head *node
	last := &head
	for ; xs != nil; xs = xs.next {
		if keep(xs.value) {
			*last = &node{value: xs.value}
			last = &(*last).next
		}
	}
	return head
}

func round(n, k int64) int64 {
	var list *node
	for ; n > 0; n-- {
		list = &node{n, list}
	}
	list = transform(func(x int64) int64 { return x*x + k }, list)
	list = filter(func(x int64) bool { return x%3 == 0 }, list)
	list = transform(func(x int64) int64 { return x / 3 }, list)
	sum := int64(0)
	for ; list != nil; list = list.next {
		sum += list.value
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
