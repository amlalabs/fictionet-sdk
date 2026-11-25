/* A FreeRTOS kernel port for the difftest: every task is a ucontext
 * coroutine in one OS thread, so a run is the same every time. Tasks switch
 * only where the kernel yields (a blocking call, a yield after waking a
 * higher-priority task), so critical sections and interrupt masks have
 * nothing to guard and are empty. The tick is not a timer: the harness
 * advances it (port.c, ft_port_step). */
#ifndef PORTMACRO_H
#define PORTMACRO_H

#include <limits.h>
#include <stdint.h>

#define portCHAR char
#define portFLOAT float
#define portDOUBLE double
#define portLONG long
#define portSHORT short
#define portSTACK_TYPE unsigned long
#define portBASE_TYPE long
#define portPOINTER_SIZE_TYPE intptr_t

typedef portSTACK_TYPE StackType_t;
typedef long BaseType_t;
typedef unsigned long UBaseType_t;
typedef unsigned long TickType_t;
#define portMAX_DELAY ((TickType_t)ULONG_MAX)
#define portTICK_TYPE_IS_ATOMIC 1

#define portSTACK_GROWTH (-1)
#define portTICK_PERIOD_MS ((TickType_t)1000 / configTICK_RATE_HZ)
#define portBYTE_ALIGNMENT 8

extern void vPortYield(void);
#define portYIELD() vPortYield()

/* The harness plays the interrupt handlers: where it wakes a task it switches
 * itself (port.c, ft_wake), so a yield "from an interrupt" has nothing to do. */
#define portYIELD_FROM_ISR(x) ((void)(x))

#define portSET_INTERRUPT_MASK_FROM_ISR() ((UBaseType_t)0)
#define portCLEAR_INTERRUPT_MASK_FROM_ISR(x) ((void)(x))
#define portDISABLE_INTERRUPTS() ((void)0)
#define portENABLE_INTERRUPTS() ((void)0)
#define portENTER_CRITICAL() ((void)0)
#define portEXIT_CRITICAL() ((void)0)

#define portTASK_FUNCTION_PROTO(vFunction, pvParameters) \
  void vFunction(void *pvParameters)
#define portTASK_FUNCTION(vFunction, pvParameters) \
  void vFunction(void *pvParameters)

#define portMEMORY_BARRIER() __asm volatile("" ::: "memory")

/* When the idle task finds nothing due for `x` ticks it hands the harness
 * the sleep (port.c): the harness steps the tick that far. */
extern void vPortSuppressTicksAndSleep(TickType_t xExpectedIdleTime);
#define portSUPPRESS_TICKS_AND_SLEEP(x) vPortSuppressTicksAndSleep(x)

#endif
