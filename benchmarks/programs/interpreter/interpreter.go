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

type kind int

const (
	num kind = iota
	variable
	add
	mul
	rem
	less
	cond
)

type expr struct {
	kind    kind
	value   int64
	a, b, c *expr
}

type list struct {
	value int64
	next  *list
}

func (l *list) lookup(i int64) int64 {
	for ; l != nil; l = l.next {
		if i == 0 {
			return l.value
		}
		i--
	}
	return 0
}

func eval(e *expr, env *list) int64 {
	switch e.kind {
	case num:
		return e.value
	case variable:
		return env.lookup(e.value)
	case add:
		return eval(e.a, env) + eval(e.b, env)
	case mul:
		return eval(e.a, env) * eval(e.b, env)
	case rem:
		return eval(e.a, env) % eval(e.b, env)
	case less:
		if eval(e.a, env) < eval(e.b, env) {
			return 1
		}
		return 0
	default:
		if eval(e.a, env) == 0 {
			return eval(e.c, env)
		}
		return eval(e.b, env)
	}
}

func op(k kind, a, b *expr) *expr { return &expr{kind: k, a: a, b: b} }
func n(v int64) *expr             { return &expr{kind: num, value: v} }
func v(i int64) *expr             { return &expr{kind: variable, value: i} }

// if (x % 7 < 3) (acc + x * x) % 1000003 else (acc * 3 + x) % 1000003
func body() *expr {
	return &expr{kind: cond,
		a: op(less, op(rem, v(0), n(7)), n(3)),
		b: op(rem, op(add, v(1), op(mul, v(0), v(0))), n(1000003)),
		c: op(rem, op(add, op(mul, v(1), n(3)), v(0)), n(1000003))}
}

func main() {
	e, limit, acc := body(), size(), int64(1)
	for x := int64(0); x < limit; x++ {
		acc = eval(e, &list{x, &list{acc, nil}})
	}
	fmt.Println(acc)
}
