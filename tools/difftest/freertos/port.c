/* The kernel port (see portmacro.h) and the harness's hold on the
 * scheduler.
 *
 * Every task is a ucontext coroutine on one stack of the port's own, in
 * one OS thread. The harness is a coroutine too: it resumes the task the
 * kernel last chose, and the idle task hands control back when nothing else
 * can run. The idle task gives itself back in two places:
 *
 *   - vApplicationIdleHook, which runs every idle loop: FT_PARK_HOOK;
 *   - vPortSuppressTicksAndSleep (configUSE_TICKLESS_IDLE 2), which the idle
 *     task calls when the next task is due in at least
 *     configEXPECTED_IDLE_TIME_BEFORE_SLEEP ticks: FT_PARK_SLEEP, with the
 *     ticks until it.
 *
 * Time moves only in ft_port_step: by the ticks until the next task is due,
 * through vTaskStepTick as a tickless port does, or by one tick the way a
 * tick interrupt does. No timer, no signal, no second thread.
 *
 * The port's state (the task table, the stacks, the harness's coroutine and
 * the park flags) is a struct ft_port in the host (port_state.h). The
 * harness side takes it as an argument; the kernel calls the port's own
 * functions (pxPortInitialiseStack, xPortStartScheduler, vPortYield,
 * vApplicationIdleHook, vPortSuppressTicksAndSleep) with nothing that could
 * carry it, so those get it from ft_running_port. */

#include <stddef.h>

#include "FreeRTOS.h"
#include "task.h"
#include "port_state.h"

typedef struct ft_task Task;

/* The TCB's first member is the pointer to the top of the task's stack
 * ("THIS MUST BE THE FIRST MEMBER OF THE TCB STRUCT", tasks.c);
 * pxPortInitialiseStack returns a pointer to the task's Task there instead,
 * which the kernel only hands back to the port. */
extern void *volatile pxCurrentTCB;

void ft_native_fail(const char *file, int line);
void ft_assert_failed(const char *file, int line) { ft_native_fail(file, line); }

static Task *current(void) { return *(Task *volatile *)pxCurrentTCB; }

static void entry(void) {
  Task *t = ft_running_port()->starting;
  t->code(t->params);
  ft_assert_failed("a task returned", 0);
}

StackType_t *pxPortInitialiseStack(StackType_t *pxTopOfStack,
                                   TaskFunction_t pxCode, void *pvParameters) {
  struct ft_port *port = ft_running_port();
  Task *t;
  (void)pxTopOfStack;
  if (port->ntasks == FT_MAX_TASKS) ft_assert_failed("more tasks than the port has", 0);
  t = &port->tasks[port->ntasks];
  getcontext(&t->ctx);
  t->ctx.uc_stack.ss_sp = port->stacks[port->ntasks];
  t->ctx.uc_stack.ss_size = FT_STACK_BYTES;
  t->ctx.uc_link = NULL;
  t->code = pxCode;
  t->params = pvParameters;
  makecontext(&t->ctx, entry, 0);
  port->ntasks++;
  return (StackType_t *)t;
}

static void switch_to(struct ft_port *port, Task *from, Task *to) {
  port->starting = to;
  swapcontext(&from->ctx, &to->ctx);
}

/* A task yields: the kernel picks the next, which may be the same. */
void vPortYield(void) {
  Task *from = current();
  Task *to;
  vTaskSwitchContext();
  to = current();
  if (to != from) switch_to(ft_running_port(), from, to);
}

/* The harness runs the task the kernel chose until the idle task parks. */
static void resume(struct ft_port *port) {
  port->park = FT_PARK_NONE;
  port->starting = current();
  swapcontext(&port->harness, &current()->ctx);
}

BaseType_t xPortStartScheduler(void) {
  resume(ft_running_port());
  return pdFALSE;
}

void vPortEndScheduler(void) {}

void vApplicationIdleHook(void) {
  struct ft_port *port = ft_running_port();
  port->park = FT_PARK_HOOK;
  swapcontext(&current()->ctx, &port->harness);
}

void vPortSuppressTicksAndSleep(TickType_t xExpectedIdleTime) {
  struct ft_port *port = ft_running_port();
  port->park = FT_PARK_SLEEP;
  port->park_ticks = xExpectedIdleTime;
  swapcontext(&current()->ctx, &port->harness);
}

/* ---- the harness side ---- */

/* Starts the scheduler; returns once every task has run to its first
 * block and the idle task has parked. */
void ft_port_start(void) { vTaskStartScheduler(); }

/* Runs the tasks until none can: the idle task parked after one more loop,
 * so that it has looked at the next due task. Afterwards the host is
 * parked in FT_PARK_SLEEP with the ticks until the next task is due, or in
 * FT_PARK_HOOK when one is due within a tick. */
void ft_port_settle(struct ft_port *port) {
  resume(port);
  if (port->park == FT_PARK_HOOK) resume(port);
}

/* The harness, as an interrupt handler, woke a task: the kernel runs it
 * the next time the host runs (a host in FT_PARK_SLEEP has the scheduler
 * suspended, and the idle task's resume picks the task up). */
void ft_port_woken(struct ft_port *port, BaseType_t woken) {
  if (woken != pdFALSE && port->park == FT_PARK_HOOK) vTaskSwitchContext();
}

/* Ticks until the next task is due after ft_port_settle: 0 if one is due
 * within a tick or less. */
TickType_t ft_port_idle_ticks(const struct ft_port *port) {
  return port->park == FT_PARK_SLEEP ? port->park_ticks : 0;
}

/* Moves time by up to `max` (at least 1) ticks, no further than the next
 * due task; returns the ticks it moved. Call after ft_port_settle; call
 * ft_port_settle again to let what became due run. */
TickType_t ft_port_step(struct ft_port *port, TickType_t max) {
  if (port->park == FT_PARK_SLEEP) {
    TickType_t n = port->park_ticks;
    TickType_t s = n < max ? n : max;
    vTaskStepTick(s);
    /* This kernel pends the deadline tick inside vTaskStepTick itself. */
    resume(port);
    return s;
  }
  if (xTaskIncrementTick() != pdFALSE) vTaskSwitchContext();
  resume(port);
  return 1;
}
