/* FreeRTOS-Plus-TCP as one difftest host, behind ft_entry (adapter.h).
 *
 * The library holds one host: the kernel, the IP task and an application
 * task, all in its own globals. `src/freertos.rs` loads the library afresh
 * for every host, so nothing here is ever torn down.
 *
 * The shim's own state, and the kernel port's, is one struct ft_host, in
 * memory the Rust side owns and passes to every call; the kernel's heap is
 * in it too (heap_5.c, given the host's heap as its one region). Callbacks
 * reach it through the argument FreeRTOS gives them: the network
 * interface's pvArgument, the application task's parameter. The kernel and
 * FreeRTOS-Plus-TCP call some of the shim's and the port's functions with
 * no argument that could carry it (configASSERT, xApplicationGetRandomNumber,
 * ulApplicationGetNextSequenceNumber and the port's hooks); those read the
 * host through `running`, the one pointer the shim keeps, set by every
 * ft_entry.
 *
 * The network interface hands each frame the IP task sends to a queue the
 * harness drains. Calls into the socket API run on the application task, as
 * FreeRTOS-Plus-TCP requires; the harness wakes it with a notification, the
 * way an interrupt would, and runs the tasks until all are blocked again.
 *
 * Sockets behave as smoltcp's do, so the harness drives every stack alike:
 * a listening socket becomes the first connection it accepts
 * (FREERTOS_SO_REUSE_LISTEN_SOCKET), CLOSE sends a FIN once the queued data
 * is out (FreeRTOS_shutdown), and nothing blocks. */

/* The failure path longjmps from a task's stack to the harness's. */
#undef _FORTIFY_SOURCE

#include <setjmp.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "FreeRTOS.h"
#include "task.h"
#include "FreeRTOS_IP.h"
#include "FreeRTOS_IP_Private.h"
#include "FreeRTOS_Routing.h"
#include "FreeRTOS_Sockets.h"
#include "NetworkBufferManagement.h"
#include "adapter.h"
#include "port_state.h"

#define EXPORT __attribute__((visibility("default")))
#define SOCKETS 1024

/* ---- the host's state ---- */

struct frame {
  struct frame *next;
  size_t len;
  uint8_t data[];
};

struct socket {
  Socket_t socket;
  /* CLOSE was called: the socket is freed once its connection ends. */
  int closing;
  /* RECEIVE gave the application the peer's FIN. */
  int fin_read;
};

/* One host. The Rust side allocates it zeroed (ft_host_size, ft_host_align)
 * and frees it after the library is done with it. */
struct ft_host {
  int failed;
  char error_text[256];
  jmp_buf failure;
  uint64_t rand_state, isn_secret;
  /* Frames the IP task sent, oldest first. */
  struct frame *out_head, *out_tail;
  /* The interface: its pvArgument is this host. */
  NetworkInterface_t interface;
  NetworkEndPoint_t endpoint4, endpoint6;
  struct socket sockets[SOCKETS];
  unsigned nsockets;
  /* The application task (its parameter is this host) and the call it
   * runs next. */
  TaskHandle_t application;
  struct ft_call *command;
  struct ft_port port;
  /* The kernel's heap (heap_5.c's one region). */
  uint8_t heap[configTOTAL_HEAP_SIZE] __attribute__((aligned(16)));
};

EXPORT size_t ft_host_size(void) { return sizeof(struct ft_host); }

EXPORT size_t ft_host_align(void) { return _Alignof(struct ft_host); }

/* The host the library runs. It is here because the kernel and
 * FreeRTOS-Plus-TCP call these with no argument that could carry it:
 * configASSERT (ft_assert_failed, then ft_native_fail),
 * xApplicationGetRandomNumber, ulApplicationGetNextSequenceNumber, and,
 * through ft_running_port, the port's pxPortInitialiseStack (its parameter
 * is the task's own, NULL for the IP and idle tasks), xPortStartScheduler,
 * vPortYield (portYIELD), vApplicationIdleHook, vPortSuppressTicksAndSleep
 * and the start function given to makecontext. ft_entry sets it to the
 * host it was given. */
static struct ft_host *running;

struct ft_port *ft_running_port(void) { return &running->port; }

/* ---- failure ---- */

/* A failed assertion ends the host: control goes back to the harness, which
 * never resumes the tasks again. */
void ft_native_fail(const char *file, int line) {
  snprintf(running->error_text, sizeof(running->error_text),
           "FreeRTOS assertion failed at %s:%d", file, line);
  running->failed = 1;
  longjmp(running->failure, 1);
}

/* ---- randomness ---- */

static uint64_t mix(uint64_t x) {
  x += 0x9e3779b97f4a7c15ull;
  x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ull;
  x = (x ^ (x >> 27)) * 0x94d049bb133111ebull;
  return x ^ (x >> 31);
}

BaseType_t xApplicationGetRandomNumber(uint32_t *number) {
  running->rand_state = mix(running->rand_state);
  *number = (uint32_t)(running->rand_state >> 32);
  return pdTRUE;
}

/* RFC 6528: ISN = M + F(localip, localport, remoteip, remoteport, secretkey),
 * M a 4 microsecond timer (the tick is 1 ms). */
uint32_t ulApplicationGetNextSequenceNumber(uint32_t source, uint16_t source_port,
                                            uint32_t destination,
                                            uint16_t destination_port) {
  uint64_t h = mix(running->isn_secret ^ source);
  h = mix(h ^ destination);
  h = mix(h ^ ((uint64_t)source_port << 16) ^ destination_port);
  return (uint32_t)h + (uint32_t)(xTaskGetTickCount() * 250u);
}

/* ---- the interface ---- */

static BaseType_t link_up(NetworkInterface_t *descriptor) {
  (void)descriptor;
  return pdPASS;
}

static BaseType_t output(NetworkInterface_t *descriptor,
                         NetworkBufferDescriptor_t *buffer, BaseType_t release) {
  struct ft_host *h = descriptor->pvArgument;
  struct frame *f = malloc(sizeof(struct frame) + buffer->xDataLength);
  if (f != NULL) {
    f->next = NULL;
    f->len = buffer->xDataLength;
    memcpy(f->data, buffer->pucEthernetBuffer, f->len);
    if (h->out_tail) h->out_tail->next = f; else h->out_head = f;
    h->out_tail = f;
  }
  if (release != pdFALSE) vReleaseNetworkBufferAndDescriptor(buffer);
  return f != NULL ? pdPASS : pdFAIL;
}

/* ---- sockets ---- */

static FreeRTOS_Socket_t *socket_at(struct ft_host *h, uint32_t i) {
  if (i >= h->nsockets || h->sockets[i].socket == FREERTOS_INVALID_SOCKET) return NULL;
  return (FreeRTOS_Socket_t *)h->sockets[i].socket;
}

static void free_socket(struct ft_host *h, uint32_t i) {
  FreeRTOS_closesocket(h->sockets[i].socket);
  h->sockets[i].socket = FREERTOS_INVALID_SOCKET;
}

static void address_of(struct freertos_sockaddr *a, const struct ft_call *call,
                       uint16_t port) {
  memset(a, 0, sizeof(*a));
  a->sin_len = sizeof(*a);
  a->sin_family = call->ipv6 ? FREERTOS_AF_INET6 : FREERTOS_AF_INET;
  a->sin_port = FreeRTOS_htons(port);
  if (call->ipv6) memcpy(a->sin_address.xIP_IPv6.ucBytes, call->address, 16);
  else memcpy(&a->sin_address.ulIP_IPv4, call->address, 4);
}

static int64_t add_socket(struct ft_host *h, Socket_t s) {
  TickType_t nonblocking = 0;
  if (s == FREERTOS_INVALID_SOCKET) return -1;
  if (h->nsockets == SOCKETS) {
    FreeRTOS_closesocket(s);
    return -1;
  }
  FreeRTOS_setsockopt(s, 0, FREERTOS_SO_RCVTIMEO, &nonblocking, sizeof(nonblocking));
  FreeRTOS_setsockopt(s, 0, FREERTOS_SO_SNDTIMEO, &nonblocking, sizeof(nonblocking));
  h->sockets[h->nsockets].socket = s;
  h->sockets[h->nsockets].closing = 0;
  h->sockets[h->nsockets].fin_read = 0;
  return h->nsockets++;
}

/* The family is the one the socket later binds or connects to: a listener
 * takes connections of either. */
static int64_t tcp_socket(struct ft_host *h, const struct ft_call *call) {
  Socket_t s = FreeRTOS_socket(FREERTOS_AF_INET, FREERTOS_SOCK_STREAM,
                               FREERTOS_IPPROTO_TCP);
  int64_t i = add_socket(h, s);
  WinProperties_t w;
  BaseType_t reuse = pdTRUE;
  if (i < 0) return i;
  /* The buffers in octets; the windows in segments, as FreeRTOS takes them. */
  w.lTxBufSize = (int32_t)call->send_bytes;
  w.lRxBufSize = (int32_t)call->receive_bytes;
  w.lTxWinSize = (int32_t)(call->send_bytes / ipconfigTCP_MSS);
  w.lRxWinSize = (int32_t)(call->receive_bytes / ipconfigTCP_MSS);
  if (w.lTxWinSize < 1) w.lTxWinSize = 1;
  if (w.lRxWinSize < 1) w.lRxWinSize = 1;
  FreeRTOS_setsockopt(s, 0, FREERTOS_SO_WIN_PROPERTIES, &w, sizeof(w));
  FreeRTOS_setsockopt(s, 0, FREERTOS_SO_REUSE_LISTEN_SOCKET, &reuse, sizeof(reuse));
  return i;
}

static int64_t udp_socket(struct ft_host *h, const struct ft_call *call) {
  Socket_t s = FreeRTOS_socket(FREERTOS_AF_INET, FREERTOS_SOCK_DGRAM,
                               FREERTOS_IPPROTO_UDP);
  struct freertos_sockaddr local;
  struct ft_call any = {0};
  BaseType_t err;
  if (s == FREERTOS_INVALID_SOCKET) return -1;
  address_of(&local, &any, call->port);
  err = FreeRTOS_bind(s, &local, sizeof(local));
  if (err != 0) {
    FreeRTOS_closesocket(s);
    return err;
  }
  return add_socket(h, s);
}

static int64_t listen_on(Socket_t s, const struct ft_call *call) {
  struct freertos_sockaddr local;
  struct ft_call any = {0};
  BaseType_t err;
  address_of(&local, &any, call->port);
  err = FreeRTOS_bind(s, &local, sizeof(local));
  return err != 0 ? err : FreeRTOS_listen(s, 1);
}

static int64_t connect_to(Socket_t s, const struct ft_call *call) {
  struct freertos_sockaddr local, remote;
  struct ft_call any = {0};
  BaseType_t err;
  any.ipv6 = call->ipv6;
  address_of(&local, &any, call->local_port);
  address_of(&remote, call, call->port);
  err = FreeRTOS_bind(s, &local, sizeof(local));
  if (err != 0) return err;
  err = FreeRTOS_connect(s, &remote, sizeof(remote));
  /* Non-blocking: the SYN is on its way. */
  return err == -pdFREERTOS_ERRNO_EWOULDBLOCK || err == -pdFREERTOS_ERRNO_EINPROGRESS ? 0 : err;
}

/* Whether the peer's FIN came in sequence: FreeRTOS-Plus-TCP then moves
 * rx.ulCurrentSequenceNumber past it (prvTCPHandleFin, and prvHandleEstablished
 * for a FIN it cannot act on yet). */
static int fin_in_sequence(const FreeRTOS_Socket_t *s) {
  const TCPWindow_t *w = &s->u.xTCP.xTCPWindow;
  return s->u.xTCP.bits.bFinRecv &&
         w->rx.ulCurrentSequenceNumber == w->rx.ulFINSequenceNumber + 1U;
}

static int64_t receive(struct ft_host *h, uint32_t i, FreeRTOS_Socket_t *s,
                       const struct ft_call *call) {
  BaseType_t n = FreeRTOS_recv(s, call->data, call->len, 0);
  if (n > 0) return n;
  if (fin_in_sequence(s)) {
    h->sockets[i].fin_read = 1;
    return -1;
  }
  return n == 0 ? 0 : -2;
}

/* RFC 9293 CLOSE, as a FreeRTOS-Plus-TCP application does it: before a
 * connection, the socket is freed (RFC 9293 3.10.4 in LISTEN and SYN-SENT);
 * in one, FreeRTOS_shutdown sends the FIN once the queued data is out, and
 * the socket is freed (FreeRTOS_closesocket) when the connection has ended,
 * which frees its port. */
static void close_socket(struct ft_host *h, uint32_t i, FreeRTOS_Socket_t *s) {
  switch (s->u.xTCP.eTCPState) {
    case eCLOSED:
    case eTCP_LISTEN:
    case eCONNECT_SYN:
    case eCLOSE_WAIT:
      free_socket(h, i);
      break;
    default:
      FreeRTOS_shutdown(s, FREERTOS_SHUT_RDWR);
      h->sockets[i].closing = 1;
      break;
  }
}

static int64_t state(struct ft_host *h, uint32_t i);

/* Closed sockets whose connection has ended, the peer's FIN (if any)
 * delivered: eCLOSE_WAIT, and CLOSED to the application (state()). */
static int ended(struct ft_host *h, uint32_t i) {
  FreeRTOS_Socket_t *s = socket_at(h, i);
  return s != NULL && h->sockets[i].closing && s->u.xTCP.eTCPState == eCLOSE_WAIT &&
         state(h, i) == 0;
}

static int any_ended(struct ft_host *h) {
  uint32_t i;
  for (i = 0; i < h->nsockets; ++i)
    if (ended(h, i)) return 1;
  return 0;
}

static void free_ended(struct ft_host *h) {
  uint32_t i;
  for (i = 0; i < h->nsockets; ++i)
    if (ended(h, i)) free_socket(h, i);
}

/* Hands the IP task the frame in `call`: 0, or -1 when no network buffer or
 * room in its queue was left. */
static int64_t input(struct ft_host *h, const struct ft_call *call) {
  /* Room for a whole frame, as its LPC18xx and Zynq drivers give: it writes
   * its answer's TCP options into the buffer of the segment it answers, past
   * the end of a short one over IPv6. */
  size_t room = call->len > ipTOTAL_ETHERNET_FRAME_SIZE ? call->len : ipTOTAL_ETHERNET_FRAME_SIZE;
  NetworkBufferDescriptor_t *b = pxGetNetworkBufferWithDescriptor(room, 0);
  IPStackEvent_t event;
  if (b == NULL) return -1;
  memcpy(b->pucEthernetBuffer, call->data, call->len);
  b->xDataLength = call->len;
  b->pxInterface = &h->interface;
  /* As FreeRTOS-Plus-TCP's own drivers do; the IP task drops a frame
   * with no end point. */
  b->pxEndPoint = FreeRTOS_MatchingEndpoint(&h->interface, b->pucEthernetBuffer);
  event.eEventType = eNetworkRxEvent;
  event.pvData = b;
  if (xSendEventStructToIPTask(&event, 0) != pdPASS) {
    vReleaseNetworkBufferAndDescriptor(b);
    return -1;
  }
  return 0;
}

/* The calls that must run on a task. */
static int64_t application_call(struct ft_host *h, struct ft_call *call) {
  FreeRTOS_Socket_t *s;
  struct freertos_sockaddr a;
  socklen_t size = sizeof(a);
  int64_t n;
  switch (call->operation) {
    case FT_POLL: free_ended(h); return 0;
    case FT_TCP_SOCKET: return tcp_socket(h, call);
    case FT_UDP_SOCKET: return udp_socket(h, call);
    case FT_INPUT: return input(h, call);
    default: break;
  }
  s = socket_at(h, call->socket);
  if (s == NULL) return call->operation == FT_RECV ? -2 : -pdFREERTOS_ERRNO_EINVAL;
  switch (call->operation) {
    case FT_LISTEN: return listen_on(s, call);
    case FT_CONNECT: return connect_to(s, call);
    case FT_SEND:
      n = FreeRTOS_send(s, call->data, call->len, 0);
      return n < 0 ? 0 : n;
    case FT_RECV: return receive(h, call->socket, s, call);
    case FT_CLOSE: close_socket(h, call->socket, s); return 0;
    case FT_ABORT:
      /* FreeRTOS-Plus-TCP has no ABORT: closing the socket frees it. */
      free_socket(h, call->socket);
      return 0;
    case FT_UDP_SEND:
      address_of(&a, call, call->port);
      n = FreeRTOS_sendto(s, call->data, call->len, 0, &a, sizeof(a));
      return n == (int64_t)call->len ? 0 : n < 0 ? n : -pdFREERTOS_ERRNO_ENOBUFS;
    case FT_UDP_RECV:
      n = FreeRTOS_recvfrom(s, call->data, call->len, 0, &a, &size);
      if (n < 0) return -1;
      call->ipv6 = a.sin_family == FREERTOS_AF_INET6;
      call->port = FreeRTOS_ntohs(a.sin_port);
      if (call->ipv6) memcpy(call->address, a.sin_address.xIP_IPv6.ucBytes, 16);
      else memcpy(call->address, &a.sin_address.ulIP_IPv4, 4);
      return n;
    default: return -pdFREERTOS_ERRNO_EINVAL;
  }
}

/* The harness's TcpState (stack.rs), in its order. FreeRTOS-Plus-TCP's
 * eCLOSE_WAIT is its end state: "Move to eCLOSE_WAIT, user may close the
 * socket" after a reset or a timeout, "wait for the user to close this
 * socket" once both FINs are acknowledged (FreeRTOS_TCP_State_Handling.c).
 * The connection is then over (CLOSED), but after a FIN the socket still
 * holds what the application has not read: until RECEIVE has given it the
 * FIN, the application sees RFC 9293's CLOSE-WAIT. */
static int64_t state(struct ft_host *h, uint32_t i) {
  FreeRTOS_Socket_t *s = socket_at(h, i);
  if (s == NULL || s->ucProtocol != FREERTOS_IPPROTO_TCP) return 0;
  switch (s->u.xTCP.eTCPState) {
    case eTCP_LISTEN: return 1;
    case eCONNECT_SYN: return 2;
    case eSYN_FIRST:
    case eSYN_RECEIVED: return 3;
    case eESTABLISHED: return 4;
    case eFIN_WAIT_1: return 5;
    case eFIN_WAIT_2: return 6;
    case eCLOSING: return 8;
    case eLAST_ACK: return 9;
    case eTIME_WAIT: return 10;
    case eCLOSE_WAIT: return fin_in_sequence(s) && !h->sockets[i].fin_read ? 7 : 0;
    case eCLOSED:
    default: return 0;
  }
}

/* ---- the application task ---- */

/* Its parameter is the host. */
static void application_task(void *parameter) {
  struct ft_host *h = parameter;
  for (;;) {
    ulTaskNotifyTake(pdTRUE, portMAX_DELAY);
    h->command->result = application_call(h, h->command);
    h->command = NULL;
  }
}

/* Runs `call` on the application task, then every task until all block. */
static void on_task(struct ft_host *h, struct ft_call *call) {
  BaseType_t woken = pdFALSE;
  h->command = call;
  vTaskNotifyGiveFromISR(h->application, &woken);
  ft_port_woken(&h->port, woken);
  ft_port_settle(&h->port);
  if (h->command != NULL) {
    snprintf(h->error_text, sizeof(h->error_text),
             "the FreeRTOS application task did not finish operation %d",
             call->operation);
    h->failed = 1;
  }
}

/* ---- the host ---- */

static int initialise(struct ft_host *h, const struct ft_config *c) {
  uint8_t mask[4] = {0}, none4[4] = {0};
  HeapRegion_t heap[2] = {{h->heap, sizeof(h->heap)}, {NULL, 0}};
  unsigned i;
  if (c->mtu != ipconfigNETWORK_MTU || c->prefix4 > 32 || c->prefix6 > 128) {
    snprintf(h->error_text, sizeof(h->error_text),
             "FreeRTOS host: MTU %u (built for %u), prefixes /%u and /%u",
             c->mtu, ipconfigNETWORK_MTU, c->prefix4, c->prefix6);
    return -1;
  }
  vPortDefineHeapRegions(heap);
  h->rand_state = c->seed;
  h->isn_secret = mix(c->seed ^ 0x5157u);
  h->interface.pcName = "difftest";
  h->interface.pvArgument = h;
  h->interface.pfInitialise = link_up;
  h->interface.pfOutput = output;
  h->interface.pfGetPhyLinkStatus = link_up;
  FreeRTOS_AddNetworkInterface(&h->interface);
  if (c->has4) {
    for (i = 0; i < c->prefix4; ++i) mask[i / 8] |= (uint8_t)(0x80u >> (i % 8));
    FreeRTOS_FillEndPoint(&h->interface, &h->endpoint4, c->ipv4, mask,
                          c->has_router4 ? c->router4 : none4, none4, c->mac);
  }
  if (c->has6) {
    IPv6_Address_t address, prefix, zero;
    memcpy(address.ucBytes, c->ipv6, 16);
    memset(prefix.ucBytes, 0, 16);
    memset(zero.ucBytes, 0, 16);
    for (i = 0; i < c->prefix6; ++i)
      prefix.ucBytes[i / 8] |= c->ipv6[i / 8] & (uint8_t)(0x80u >> (i % 8));
    FreeRTOS_FillEndPoint_IPv6(&h->interface, &h->endpoint6, &address, &prefix,
                               c->prefix6, &zero, &zero, c->mac);
  }
  if (FreeRTOS_IPInit_Multi() != pdPASS) return -1;
  if (xTaskCreate(application_task, "application", configMINIMAL_STACK_SIZE, h,
                  tskIDLE_PRIORITY + 1, &h->application) != pdPASS)
    return -1;
  ft_port_start();
  ft_port_settle(&h->port);
  return 0;
}

/* Runs the host up to `now_ms`, one due task at a time. */
static void advance(struct ft_host *h, TickType_t now_ms) {
  while (xTaskGetTickCount() < now_ms) {
    ft_port_settle(&h->port);
    ft_port_step(&h->port, now_ms - xTaskGetTickCount());
  }
  ft_port_settle(&h->port);
}

static int64_t next_us(const struct ft_host *h) {
  TickType_t now = xTaskGetTickCount();
  TickType_t idle = ft_port_idle_ticks(&h->port);
  if (idle >= portMAX_DELAY - now) return -1;
  /* Parked with a task due within a tick: the next tick. */
  return (int64_t)(now + (idle ? idle : 1)) * 1000;
}

static int64_t send_queue(struct ft_host *h, uint32_t i) {
  FreeRTOS_Socket_t *s = socket_at(h, i);
  if (s == NULL || s->ucProtocol != FREERTOS_IPPROTO_TCP) return 0;
  return FreeRTOS_tx_size(s) > 0 ? FreeRTOS_tx_size(s) : 0;
}

EXPORT int ft_entry(struct ft_host *h, struct ft_call *call) {
  running = h;
  if (h->failed) return -1;
  if (setjmp(h->failure)) return -1;
  switch (call->operation) {
    case FT_INIT:
      if (initialise(h, (const struct ft_config *)call->data) != 0) h->failed = 1;
      break;
    case FT_POLL:
      advance(h, (TickType_t)(call->now_us / 1000));
      if (any_ended(h)) on_task(h, call);
      break;
    case FT_FRAME_LEN: call->result = h->out_head ? (int64_t)h->out_head->len : -1; break;
    case FT_FRAME_POP: {
      struct frame *f = h->out_head;
      if (f == NULL || call->len < f->len) return -1;
      memcpy(call->data, f->data, f->len);
      h->out_head = f->next;
      if (h->out_head == NULL) h->out_tail = NULL;
      free(f);
      break;
    }
    case FT_NEXT: call->result = next_us(h); break;
    case FT_STATE: call->result = state(h, call->socket); break;
    case FT_SEND_QUEUE: call->result = send_queue(h, call->socket); break;
    default: on_task(h, call); break;
  }
  return h->failed ? -1 : 0;
}

EXPORT const char *ft_error(const struct ft_host *h) { return h->error_text; }
