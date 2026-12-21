// Package simclock is a tcpip.Clock on time its user moves: gVisor's
// stack reads time and arms timers only through tcpip.Clock, so the
// harness owns time. Timers fire when the harness advances the clock past
// them, in deadline order, each at its own deadline. Settle waits for the
// stack's goroutines to finish what a call set off.
package simclock

import (
	"container/heap"
	"runtime"
	"runtime/metrics"
	"sync"
	"time"

	"gvisor.dev/gvisor/pkg/tcpip"
)

// epoch is the wall time the clock starts at (the value is arbitrary;
// a fixed one keeps runs alike).
func epoch() time.Time { return time.Date(2026, 1, 1, 0, 0, 0, 0, time.UTC) }

type simTimer struct {
	clock *Clock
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

// Clock implements tcpip.Clock on time the harness moves.
type Clock struct {
	// settler waits for the goroutines each timer sets off.
	settler *Settler
	mu      sync.Mutex
	now     int64
	seq     uint64
	timers  timerHeap
}

var _ tcpip.Clock = (*Clock)(nil)

// NewClock is a clock at its start that settles with `settler`.
func NewClock(settler *Settler) *Clock { return &Clock{settler: settler} }

func (c *Clock) Now() time.Time {
	c.mu.Lock()
	defer c.mu.Unlock()
	return epoch().Add(time.Duration(c.now))
}

func (c *Clock) NowMonotonic() tcpip.MonotonicTime {
	c.mu.Lock()
	defer c.mu.Unlock()
	return tcpip.MonotonicTime{}.Add(time.Duration(c.now))
}

func (c *Clock) AfterFunc(d time.Duration, f func()) tcpip.Timer {
	t := &simTimer{clock: c, f: f, index: -1}
	c.mu.Lock()
	c.armLocked(t, d)
	c.mu.Unlock()
	return t
}

func (c *Clock) armLocked(t *simTimer, d time.Duration) {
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

// Next gives the earliest deadline (ns from the start), if any timer is
// armed.
func (c *Clock) Next() (int64, bool) {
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
func (c *Clock) fireOne(to int64) *simTimer {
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

// Advance runs every timer due by `to` (ns from the start), each at its
// own time, each in its own goroutine as tcpip.Clock asks, settling after
// each.
func (c *Clock) Advance(to int64) {
	for {
		t := c.fireOne(to)
		if t == nil {
			break
		}
		go t.f()
		c.settler.Settle()
	}
	c.settler.Settle()
}

// NowNanos is the clock's time, ns from the start.
func (c *Clock) NowNanos() int64 {
	c.mu.Lock()
	defer c.mu.Unlock()
	return c.now
}

// Settler waits for the goroutines a call set off. Its program makes one
// and passes it to whatever settles.
type Settler struct {
	// runnable is the runtime metric Settle reads, kept so that reading
	// it allocates nothing.
	runnable []metrics.Sample
}

// NewSettler is a settler for one program.
func NewSettler() *Settler {
	return &Settler{runnable: []metrics.Sample{{Name: "/sched/goroutines/runnable:goroutines"}}}
}

// Settle yields until no goroutine is ready to run: on one P (GOMAXPROCS
// 1), the stack has then done everything the last call set off.
func (s *Settler) Settle() {
	for quiet := 0; quiet < 3; {
		runtime.Gosched()
		metrics.Read(s.runnable)
		if s.runnable[0].Value.Uint64() == 0 {
			quiet++
		} else {
			quiet = 0
		}
	}
}
