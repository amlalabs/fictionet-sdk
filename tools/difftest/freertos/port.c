/* The kernel port (see portmacro.h) and the harness's hold on the
 * scheduler.
 *
 * Every task is a ucontext coroutine on one stack of this file's own, in
 * one OS thread. The harness is a coroutine too: it resumes the task the
 * kernel last chose, and the idle task hands control back when nothing else
 * can run. The idle task gives itself back in two places:
 *
 *   - vApplicationIdleHook, which runs every idle loop: PARK_HOOK;
 *   - vPortSuppressTicksAndSleep (configUSE_TICKLESS_IDLE 2), which the idle
 *     task calls when the next task is due in at least
 *     configEXPECTED_IDLE_TIME_BEFORE_SLEEP ticks: PARK_SLEEP, with the
 *     ticks until it.
 *
 * Time moves only in ft_step: by the ticks until the next task is due,
 * through vTaskStepTick as a tickless port does, or by one tick the way a
 * tick interrupt does. No timer, no signal, no second thread. */

#include <stddef.h>
#include <ucontext.h>

#include "FreeRTOS.h"
#include "task.h"

#define MAX_TASKS 8
#define STACK_BYTES (512 * 1024)

typedef struct {
  ucontext_t ctx;
  TaskFunction_t code;
  void *params;
} Task;

/* The TCB's first member is the pointer to the top of the task's stack
 * ("THIS MUST BE THE FIRST MEMBER OF THE TCB STRUCT", tasks.c);
 * pxPortInitialiseStack returns a pointer to the task's Task there instead,
 * which the kernel only hands back to the port. */
extern void *volatile pxCurrentTCB;

static Task tasks[MAX_TASKS];
static unsigned char stacks[MAX_TASKS][STACK_BYTES] __attribute__((aligned(16)));
static int ntasks;
static Task *starting;
static ucontext_t harness;

enum { PARK_NONE, PARK_HOOK, PARK_SLEEP };
static volatile int park;
static volatile TickType_t park_ticks;

void ft_native_fail(const char *file, int line);
void ft_assert_failed(const char *file, int line) { ft_native_fail(file, line); }

static Task *current(void) { return *(Task *volatile *)pxCurrentTCB; }

static void entry(void) {
  Task *t = starting;
  t->code(t->params);
  ft_assert_failed("a task returned", 0);
}

StackType_t *pxPortInitialiseStack(StackType_t *pxTopOfStack,
                                   TaskFunction_t pxCode, void *pvParameters) {
  Task *t;
  (void)pxTopOfStack;
  if (ntasks == MAX_TASKS) ft_assert_failed("more tasks than the port has", 0);
  t = &tasks[ntasks];
  getcontext(&t->ctx);
  t->ctx.uc_stack.ss_sp = stacks[ntasks];
  t->ctx.uc_stack.ss_size = STACK_BYTES;
  t->ctx.uc_link = NULL;
  t->code = pxCode;
  t->params = pvParameters;
  makecontext(&t->ctx, entry, 0);
  ntasks++;
  return (StackType_t *)t;
}

static void switch_to(Task *from, Task *to) {
  starting = to;
  swapcontext(&from->ctx, &to->ctx);
}

/* A task yields: the kernel picks the next, which may be the same. */
void vPortYield(void) {
  Task *from = current();
  Task *to;
  vTaskSwitchContext();
  to = current();
  if (to != from) switch_to(from, to);
}

/* The harness runs the task the kernel chose until the idle task parks. */
static void resume(void) {
  park = PARK_NONE;
  starting = current();
  swapcontext(&harness, &current()->ctx);
}

BaseType_t xPortStartScheduler(void) {
  resume();
  return pdFALSE;
}

void vPortEndScheduler(void) {}

void vApplicationIdleHook(void) {
  park = PARK_HOOK;
  swapcontext(&current()->ctx, &harness);
}

void vPortSuppressTicksAndSleep(TickType_t xExpectedIdleTime) {
  park = PARK_SLEEP;
  park_ticks = xExpectedIdleTime;
  swapcontext(&current()->ctx, &harness);
}

/* ---- the harness side ---- */

/* Starts the scheduler; returns once every task has run to its first
 * block and the idle task has parked. */
void ft_port_start(void) { vTaskStartScheduler(); }

/* Runs the tasks until none can: the idle task parked after one more loop,
 * so that it has looked at the next due task. Afterwards the host is
 * parked in PARK_SLEEP with the ticks until the next task is due, or in
 * PARK_HOOK when one is due within a tick. */
void ft_port_settle(void) {
  resume();
  if (park == PARK_HOOK) resume();
}

/* The harness, as an interrupt handler, woke a task: the kernel runs it
 * the next time the host runs (a host in PARK_SLEEP has the scheduler
 * suspended, and the idle task's resume picks the task up). */
void ft_port_woken(BaseType_t woken) {
  if (woken != pdFALSE && park == PARK_HOOK) vTaskSwitchContext();
}

/* Ticks until the next task is due after ft_port_settle: 0 if one is due
 * within a tick or less. */
TickType_t ft_port_idle_ticks(void) {
  return park == PARK_SLEEP ? park_ticks : 0;
}

/* Moves time by up to `max` (at least 1) ticks, no further than the next
 * due task; returns the ticks it moved. Call after ft_port_settle; call
 * ft_port_settle again to let what became due run. */
TickType_t ft_port_step(TickType_t max) {
  if (park == PARK_SLEEP) {
    TickType_t n = park_ticks;
    TickType_t s = n < max ? n : max;
    vTaskStepTick(s);
    /* This kernel pends the deadline tick inside vTaskStepTick itself. */
    resume();
    return s;
  }
  if (xTaskIncrementTick() != pdFALSE) vTaskSwitchContext();
  resume();
  return 1;
}
