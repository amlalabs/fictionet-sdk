/* FreeRTOS-Plus-TCP as one difftest host, behind ft_entry (adapter.h).
 *
 * The library holds one host: the kernel, the IP task and an application
 * task, all in its own globals. `src/freertos.rs` loads the library afresh
 * for every host, so nothing here is ever torn down.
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

#define EXPORT __attribute__((visibility("default")))
#define SOCKETS 64

void ft_port_start(void);
void ft_port_settle(void);
void ft_port_woken(BaseType_t woken);
TickType_t ft_port_idle_ticks(void);
TickType_t ft_port_step(TickType_t max);

/* heap_4.c's heap (configAPPLICATION_ALLOCATED_HEAP). */
uint8_t ucHeap[configTOTAL_HEAP_SIZE];

/* ---- failure ---- */

static int failed;
static char error_text[256];
static jmp_buf failure;

/* A failed assertion ends the host: control goes back to the harness, which
 * never resumes the tasks again. */
void ft_native_fail(const char *file, int line) {
  snprintf(error_text, sizeof(error_text), "FreeRTOS assertion failed at %s:%d",
           file, line);
  failed = 1;
  longjmp(failure, 1);
}

/* ---- randomness ---- */

static uint64_t rand_state, isn_secret;

static uint64_t mix(uint64_t x) {
  x += 0x9e3779b97f4a7c15ull;
  x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ull;
  x = (x ^ (x >> 27)) * 0x94d049bb133111ebull;
  return x ^ (x >> 31);
}

BaseType_t xApplicationGetRandomNumber(uint32_t *number) {
  rand_state = mix(rand_state);
  *number = (uint32_t)(rand_state >> 32);
  return pdTRUE;
}

/* RFC 6528: ISN = M + F(localip, localport, remoteip, remoteport, secretkey),
 * M a 4 microsecond timer (the tick is 1 ms). */
uint32_t ulApplicationGetNextSequenceNumber(uint32_t source, uint16_t source_port,
                                            uint32_t destination,
                                            uint16_t destination_port) {
  uint64_t h = mix(isn_secret ^ source);
  h = mix(h ^ destination);
  h = mix(h ^ ((uint64_t)source_port << 16) ^ destination_port);
  return (uint32_t)h + (uint32_t)(xTaskGetTickCount() * 250u);
}

/* ---- the interface ---- */

struct frame {
  struct frame *next;
  size_t len;
  uint8_t data[];
};

static struct frame *out_head, *out_tail;
static NetworkInterface_t interface;
static NetworkEndPoint_t endpoint4, endpoint6;

static BaseType_t link_up(NetworkInterface_t *descriptor) {
  (void)descriptor;
  return pdPASS;
}

static BaseType_t output(NetworkInterface_t *descriptor,
                         NetworkBufferDescriptor_t *buffer, BaseType_t release) {
  struct frame *f = malloc(sizeof(struct frame) + buffer->xDataLength);
  (void)descriptor;
  if (f != NULL) {
    f->next = NULL;
    f->len = buffer->xDataLength;
    memcpy(f->data, buffer->pucEthernetBuffer, f->len);
    if (out_tail) out_tail->next = f; else out_head = f;
    out_tail = f;
  }
  if (release != pdFALSE) vReleaseNetworkBufferAndDescriptor(buffer);
  return f != NULL ? pdPASS : pdFAIL;
}

/* ---- sockets ---- */

static struct {
  Socket_t socket;
  /* CLOSE was called: the socket is freed once its connection ends. */
  int closing;
  /* RECEIVE gave the application the peer's FIN. */
  int fin_read;
} sockets[SOCKETS];
static unsigned nsockets;

static FreeRTOS_Socket_t *socket_at(uint32_t i) {
  if (i >= nsockets || sockets[i].socket == FREERTOS_INVALID_SOCKET) return NULL;
  return (FreeRTOS_Socket_t *)sockets[i].socket;
}

static void free_socket(uint32_t i) {
  FreeRTOS_closesocket(sockets[i].socket);
  sockets[i].socket = FREERTOS_INVALID_SOCKET;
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

static int64_t add_socket(Socket_t s) {
  TickType_t nonblocking = 0;
  if (s == FREERTOS_INVALID_SOCKET) return -1;
  if (nsockets == SOCKETS) {
    FreeRTOS_closesocket(s);
    return -1;
  }
  FreeRTOS_setsockopt(s, 0, FREERTOS_SO_RCVTIMEO, &nonblocking, sizeof(nonblocking));
  FreeRTOS_setsockopt(s, 0, FREERTOS_SO_SNDTIMEO, &nonblocking, sizeof(nonblocking));
  sockets[nsockets].socket = s;
  sockets[nsockets].closing = 0;
  sockets[nsockets].fin_read = 0;
  return nsockets++;
}

/* The family is the one the socket later binds or connects to: a listener
 * takes connections of either. */
static int64_t tcp_socket(const struct ft_call *call) {
  Socket_t s = FreeRTOS_socket(FREERTOS_AF_INET, FREERTOS_SOCK_STREAM,
                               FREERTOS_IPPROTO_TCP);
  int64_t i = add_socket(s);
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

static int64_t udp_socket(const struct ft_call *call) {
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
  return add_socket(s);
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

static int64_t receive(uint32_t i, FreeRTOS_Socket_t *s, const struct ft_call *call) {
  BaseType_t n = FreeRTOS_recv(s, call->data, call->len, 0);
  if (n > 0) return n;
  if (fin_in_sequence(s)) {
    sockets[i].fin_read = 1;
    return -1;
  }
  return n == 0 ? 0 : -2;
}

/* RFC 9293 CLOSE, as a FreeRTOS-Plus-TCP application does it: before a
 * connection, the socket is freed (RFC 9293 3.10.4 in LISTEN and SYN-SENT);
 * in one, FreeRTOS_shutdown sends the FIN once the queued data is out, and
 * the socket is freed (FreeRTOS_closesocket) when the connection has ended,
 * which frees its port. */
static void close_socket(uint32_t i, FreeRTOS_Socket_t *s) {
  switch (s->u.xTCP.eTCPState) {
    case eCLOSED:
    case eTCP_LISTEN:
    case eCONNECT_SYN:
    case eCLOSE_WAIT:
      free_socket(i);
      break;
    default:
      FreeRTOS_shutdown(s, FREERTOS_SHUT_RDWR);
      sockets[i].closing = 1;
      break;
  }
}

static int64_t state(uint32_t i);

/* Closed sockets whose connection has ended, the peer's FIN (if any)
 * delivered: eCLOSE_WAIT, and CLOSED to the application (state()). */
static int ended(uint32_t i) {
  FreeRTOS_Socket_t *s = socket_at(i);
  return s != NULL && sockets[i].closing && s->u.xTCP.eTCPState == eCLOSE_WAIT &&
         state(i) == 0;
}

static int any_ended(void) {
  uint32_t i;
  for (i = 0; i < nsockets; ++i)
    if (ended(i)) return 1;
  return 0;
}

static void free_ended(void) {
  uint32_t i;
  for (i = 0; i < nsockets; ++i)
    if (ended(i)) free_socket(i);
}

/* The calls that must run on a task. */
static int64_t application_call(struct ft_call *call) {
  FreeRTOS_Socket_t *s;
  struct freertos_sockaddr a;
  socklen_t size = sizeof(a);
  int64_t n;
  switch (call->operation) {
    case FT_POLL: free_ended(); return 0;
    case FT_TCP_SOCKET: return tcp_socket(call);
    case FT_UDP_SOCKET: return udp_socket(call);
    case FT_INPUT: {
      NetworkBufferDescriptor_t *b = pxGetNetworkBufferWithDescriptor(call->len, 0);
      IPStackEvent_t event;
      if (b == NULL) return -1;
      memcpy(b->pucEthernetBuffer, call->data, call->len);
      b->xDataLength = call->len;
      b->pxInterface = &interface;
      /* As FreeRTOS-Plus-TCP's own drivers do; the IP task drops a frame
       * with no end point. */
      b->pxEndPoint = FreeRTOS_MatchingEndpoint(&interface, b->pucEthernetBuffer);
      event.eEventType = eNetworkRxEvent;
      event.pvData = b;
      if (xSendEventStructToIPTask(&event, 0) != pdPASS) {
        vReleaseNetworkBufferAndDescriptor(b);
        return -1;
      }
      return 0;
    }
    default: break;
  }
  s = socket_at(call->socket);
  if (s == NULL) return call->operation == FT_RECV ? -2 : -pdFREERTOS_ERRNO_EINVAL;
  switch (call->operation) {
    case FT_LISTEN: return listen_on(s, call);
    case FT_CONNECT: return connect_to(s, call);
    case FT_SEND:
      n = FreeRTOS_send(s, call->data, call->len, 0);
      return n < 0 ? 0 : n;
    case FT_RECV: return receive(call->socket, s, call);
    case FT_CLOSE: close_socket(call->socket, s); return 0;
    case FT_ABORT:
      /* FreeRTOS-Plus-TCP has no ABORT: closing the socket frees it. */
      free_socket(call->socket);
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
static int64_t state(uint32_t i) {
  FreeRTOS_Socket_t *s = socket_at(i);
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
    case eCLOSE_WAIT: return fin_in_sequence(s) && !sockets[i].fin_read ? 7 : 0;
    case eCLOSED:
    default: return 0;
  }
}

/* ---- the application task ---- */

static TaskHandle_t application;
static struct ft_call *command;

static void application_task(void *unused) {
  (void)unused;
  for (;;) {
    ulTaskNotifyTake(pdTRUE, portMAX_DELAY);
    command->result = application_call(command);
    command = NULL;
  }
}

/* Runs `call` on the application task, then every task until all block. */
static void on_task(struct ft_call *call) {
  BaseType_t woken = pdFALSE;
  command = call;
  vTaskNotifyGiveFromISR(application, &woken);
  ft_port_woken(woken);
  ft_port_settle();
  if (command != NULL) {
    snprintf(error_text, sizeof(error_text),
             "the FreeRTOS application task did not finish operation %d",
             call->operation);
    failed = 1;
  }
}

/* ---- the host ---- */

static int initialise(const struct ft_config *c) {
  uint8_t mask[4] = {0}, none4[4] = {0};
  unsigned i;
  if (c->mtu != ipconfigNETWORK_MTU || c->prefix4 > 32 || c->prefix6 > 128) {
    snprintf(error_text, sizeof(error_text),
             "FreeRTOS host: MTU %u (built for %u), prefixes /%u and /%u",
             c->mtu, ipconfigNETWORK_MTU, c->prefix4, c->prefix6);
    return -1;
  }
  rand_state = c->seed;
  isn_secret = mix(c->seed ^ 0x5157u);
  interface.pcName = "difftest";
  interface.pfInitialise = link_up;
  interface.pfOutput = output;
  interface.pfGetPhyLinkStatus = link_up;
  FreeRTOS_AddNetworkInterface(&interface);
  if (c->has4) {
    for (i = 0; i < c->prefix4; ++i) mask[i / 8] |= (uint8_t)(0x80u >> (i % 8));
    FreeRTOS_FillEndPoint(&interface, &endpoint4, c->ipv4, mask,
                          c->has_router4 ? c->router4 : none4, none4, c->mac);
  }
  if (c->has6) {
    IPv6_Address_t address, prefix, zero;
    memcpy(address.ucBytes, c->ipv6, 16);
    memset(prefix.ucBytes, 0, 16);
    memset(zero.ucBytes, 0, 16);
    for (i = 0; i < c->prefix6; ++i)
      prefix.ucBytes[i / 8] |= c->ipv6[i / 8] & (uint8_t)(0x80u >> (i % 8));
    FreeRTOS_FillEndPoint_IPv6(&interface, &endpoint6, &address, &prefix,
                               c->prefix6, &zero, &zero, c->mac);
  }
  if (FreeRTOS_IPInit_Multi() != pdPASS) return -1;
  if (xTaskCreate(application_task, "application", configMINIMAL_STACK_SIZE, NULL,
                  tskIDLE_PRIORITY + 1, &application) != pdPASS)
    return -1;
  ft_port_start();
  ft_port_settle();
  return 0;
}

/* Runs the host up to `now_ms`, one due task at a time. */
static void advance(TickType_t now_ms) {
  while (xTaskGetTickCount() < now_ms) {
    ft_port_settle();
    ft_port_step(now_ms - xTaskGetTickCount());
  }
  ft_port_settle();
}

static int64_t next_us(void) {
  TickType_t now = xTaskGetTickCount();
  TickType_t idle = ft_port_idle_ticks();
  if (idle >= portMAX_DELAY - now) return -1;
  /* Parked with a task due within a tick: the next tick. */
  return (int64_t)(now + (idle ? idle : 1)) * 1000;
}

static int64_t send_queue(uint32_t i) {
  FreeRTOS_Socket_t *s = socket_at(i);
  if (s == NULL || s->ucProtocol != FREERTOS_IPPROTO_TCP) return 0;
  return FreeRTOS_tx_size(s) > 0 ? FreeRTOS_tx_size(s) : 0;
}

EXPORT int ft_entry(struct ft_call *call) {
  if (failed) return -1;
  if (setjmp(failure)) return -1;
  switch (call->operation) {
    case FT_INIT:
      if (initialise((const struct ft_config *)call->data) != 0) failed = 1;
      break;
    case FT_POLL:
      advance((TickType_t)(call->now_us / 1000));
      if (any_ended()) on_task(call);
      break;
    case FT_FRAME_LEN: call->result = out_head ? (int64_t)out_head->len : -1; break;
    case FT_FRAME_POP: {
      struct frame *f = out_head;
      if (f == NULL || call->len < f->len) return -1;
      memcpy(call->data, f->data, f->len);
      out_head = f->next;
      if (out_head == NULL) out_tail = NULL;
      free(f);
      break;
    }
    case FT_NEXT: call->result = next_us(); break;
    case FT_STATE: call->result = state(call->socket); break;
    case FT_SEND_QUEUE: call->result = send_queue(call->socket); break;
    default: on_task(call); break;
  }
  return failed ? -1 : 0;
}

EXPORT const char *ft_error(void) { return error_text; }
