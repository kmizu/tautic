package main

import (
	"fmt"
	"math"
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

type body struct {
	x, y, z, vx, vy, vz, mass float64
}

// The sun and the four largest planets.
var start = []body{
	{0.0, 0.0, 0.0, -0.000387663, -0.003265898, 0.0000240100, 39.47841760435743},
	{4.841431442, -1.160320044, -0.103622044, 0.606326393, 2.811986845, -0.025218361, 0.037693675},
	{8.343366718, 4.124798564, -0.403523417, -1.010774346, 1.825662371, 0.008415761, 0.011286326},
	{12.894369562, -15.111151402, -0.223307579, 1.082791006, 0.868713018, -0.010832637, 0.001723724},
	{15.379697115, -25.919314610, 0.179258773, 0.979090732, 0.594698999, -0.034755956, 0.002033687},
}

type node struct {
	body body
	next *node
}

func step(bodies *node) *node {
	var result *node
	end := &result
	for n := bodies; n != nil; n = n.next {
		b := n.body
		vx, vy, vz := b.vx, b.vy, b.vz
		for m := bodies; m != nil; m = m.next {
			o := &m.body
			dx, dy, dz := o.x-b.x, o.y-b.y, o.z-b.z
			square := dx*dx + dy*dy + dz*dz
			if square != 0 {
				force := 0.01 * o.mass / (square * math.Sqrt(square))
				vx, vy, vz = vx+dx*force, vy+dy*force, vz+dz*force
			}
		}
		*end = &node{body: body{b.x + 0.01*vx, b.y + 0.01*vy, b.z + 0.01*vz, vx, vy, vz, b.mass}}
		end = &(*end).next
	}
	return result
}

func energy(bodies *node) float64 {
	sum := 0.0
	for n := bodies; n != nil; n = n.next {
		b := &n.body
		sum += 0.5 * b.mass * (b.vx*b.vx + b.vy*b.vy + b.vz*b.vz)
		for m := n.next; m != nil; m = m.next {
			dx, dy, dz := b.x-m.body.x, b.y-m.body.y, b.z-m.body.z
			sum -= b.mass * m.body.mass / math.Sqrt(dx*dx+dy*dy+dz*dz)
		}
	}
	return sum
}

func main() {
	var bodies *node
	for i := len(start) - 1; i >= 0; i-- {
		bodies = &node{start[i], bodies}
	}
	for range size() {
		bodies = step(bodies)
	}
	fmt.Printf("%.9f\n", energy(bodies))
}
