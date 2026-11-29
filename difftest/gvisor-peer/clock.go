package main

// The simulated clock: gVisor's stack reads time and arms timers only
// through tcpip.Clock, so the harness owns time. Timers fire when the
// harness advances the clock past them, in deadline order, each at its
// own deadline.

import (
	"container/heap"
	"sync"
	"time"

	"gvisor.dev/gvisor/pkg/tcpip"
)

// epoch is the wall time the clock starts at (the value is arbitrary;
// a fixed one keeps runs alike).
var epoch = time.Date(2026, 1, 1, 0, 0, 0, 0, time.UTC)

type simTimer struct {
	clock *simClock
	f     func()
	when  int64 // ns since the clock's start
	seq   uint64
	index int // in the heap, or -1 when not armed
}

type timerHeap []*simTimer

func (h timerHeap) Len() int { return len(h) }
func (h timerHeap) Less(i, j int) bool {
	if h[i].when != h[j].when {
		return h[i].when < h[j].when
	}
	return h[i].seq < h[j].seq
}
func (h timerHeap) Swap(i, j int) {
	h[i], h[j] = h[j], h[i]
	h[i].index = i
	h[j].index = j
}
func (h *timerHeap) Push(x any) {
	t := x.(*simTimer)
	t.index = len(*h)
	*h = append(*h, t)
}
func (h *timerHeap) Pop() any {
	old := *h
	t := old[len(old)-1]
	old[len(old)-1] = nil
	*h = old[:len(old)-1]
	t.index = -1
	return t
}

// simClock implements tcpip.Clock on time the harness moves.
type simClock struct {
	mu     sync.Mutex
	now    int64
	seq    uint64
	timers timerHeap
}

var _ tcpip.Clock = (*simClock)(nil)

func (c *simClock) Now() time.Time {
	c.mu.Lock()
	defer c.mu.Unlock()
	return epoch.Add(time.Duration(c.now))
}

func (c *simClock) NowMonotonic() tcpip.MonotonicTime {
	c.mu.Lock()
	defer c.mu.Unlock()
	return tcpip.MonotonicTime{}.Add(time.Duration(c.now))
}

func (c *simClock) AfterFunc(d time.Duration, f func()) tcpip.Timer {
	t := &simTimer{clock: c, f: f, index: -1}
	c.mu.Lock()
	c.armLocked(t, d)
	c.mu.Unlock()
	return t
}

func (c *simClock) armLocked(t *simTimer, d time.Duration) {
	if d < 0 {
		d = 0
	}
	if t.index >= 0 {
		heap.Remove(&c.timers, t.index)
	}
	c.seq++
	t.when = c.now + int64(d)
	t.seq = c.seq
	heap.Push(&c.timers, t)
}

func (t *simTimer) Stop() bool {
	c := t.clock
	c.mu.Lock()
	defer c.mu.Unlock()
	if t.index < 0 {
		return false
	}
	heap.Remove(&c.timers, t.index)
	return true
}

func (t *simTimer) Reset(d time.Duration) {
	c := t.clock
	c.mu.Lock()
	c.armLocked(t, d)
	c.mu.Unlock()
}

// next gives the earliest deadline, if any timer is armed.
func (c *simClock) next() (int64, bool) {
	c.mu.Lock()
	defer c.mu.Unlock()
	if len(c.timers) == 0 {
		return 0, false
	}
	return c.timers[0].when, true
}

// fireOne moves the clock to the earliest deadline at or before `to` and
// takes that timer off; with none, it moves the clock to `to` and gives
// nil.
func (c *simClock) fireOne(to int64) *simTimer {
	c.mu.Lock()
	defer c.mu.Unlock()
	if len(c.timers) > 0 && c.timers[0].when <= to {
		t := heap.Pop(&c.timers).(*simTimer)
		if t.when > c.now {
			c.now = t.when
		}
		return t
	}
	if to > c.now {
		c.now = to
	}
	return nil
}
