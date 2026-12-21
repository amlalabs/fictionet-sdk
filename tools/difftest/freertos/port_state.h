/* The kernel port's state for one host (port.c): each task's coroutine and
 * stack, and where the idle task last handed control back to the harness.
 * It is part of the host's struct (shim.c), in memory the Rust side owns. */
#ifndef FT_PORT_STATE_H
#define FT_PORT_STATE_H

#include <ucontext.h>

#include "FreeRTOS.h"

#define FT_MAX_TASKS 8
#define FT_STACK_BYTES (512 * 1024)

/* One task: its coroutine, and the function it runs with its parameter. */
struct ft_task {
  ucontext_t ctx;
  TaskFunction_t code;
  void *params;
};

/* Where the idle task last parked (port.c). */
enum ft_park { FT_PARK_NONE, FT_PARK_HOOK, FT_PARK_SLEEP };

struct ft_port {
  struct ft_task tasks[FT_MAX_TASKS];
  unsigned char stacks[FT_MAX_TASKS][FT_STACK_BYTES] __attribute__((aligned(16)));
  int ntasks;
  /* The task a switch starts, for its first run (port.c, entry). */
  struct ft_task *starting;
  /* The harness's own coroutine. */
  ucontext_t harness;
  volatile int park;
  volatile TickType_t park_ticks;
};

/* The port of the host the library runs (shim.c): the kernel calls the
 * port's hooks with no argument that could carry it. */
struct ft_port *ft_running_port(void);

/* The harness side (port.c). */
void ft_port_start(void);
void ft_port_settle(struct ft_port *port);
void ft_port_woken(struct ft_port *port, BaseType_t woken);
TickType_t ft_port_idle_ticks(const struct ft_port *port);
TickType_t ft_port_step(struct ft_port *port, TickType_t max);

#endif
