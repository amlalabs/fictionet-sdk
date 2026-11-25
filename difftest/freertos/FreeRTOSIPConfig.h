/* FreeRTOS-Plus-TCP V4.4.2 built for the difftest: IPv4 and IPv6 on one
 * network interface that moves frames in memory (shim.c), the stack
 * checking and filling every checksum itself. Everything not set here is the
 * stack's own default (source/include/FreeRTOSIPConfigDefaults.h): among
 * them no TCP keep-alive, the 30 s hang protection and the MSS of
 * ipconfigNETWORK_MTU - 40. */
#ifndef FREERTOS_IP_CONFIG_H
#define FREERTOS_IP_CONFIG_H

#define ipconfigBYTE_ORDER pdFREERTOS_LITTLE_ENDIAN
#define ipconfigUSE_IPv4 1
#define ipconfigUSE_IPv6 1
/* Addresses are set, not learned: no router advertisements, no DHCP or DNS
 * client (the in-process suite does not use them). */
#define ipconfigUSE_RA 0
#define ipconfigUSE_DHCP 0
#define ipconfigUSE_DNS 0

/* IPv4 TTL 64, the harness's default for every stack (FreeRTOS-Plus-TCP's
 * own is 128). Its IPv6 hop limit is 128 with no setting
 * (FreeRTOS_TCP_Transmission_IPv6.c, FreeRTOS_UDP_IPv6.c). */
#define ipconfigTCP_TIME_TO_LIVE 64
#define ipconfigUDP_TIME_TO_LIVE 64

#define ipconfigNETWORK_MTU 1500
#define ipconfigUSE_TCP 1
/* Room for the largest buffer the settings sweep asks for (1 MiB). */
#define ipconfigNUM_NETWORK_BUFFER_DESCRIPTORS 2048
#define ipconfigEVENT_QUEUE_LENGTH (ipconfigNUM_NETWORK_BUFFER_DESCRIPTORS + 16)
#define ipconfigTCP_WIN_SEG_COUNT 4096

#define ipconfigIP_TASK_STACK_SIZE_WORDS configMINIMAL_STACK_SIZE
#define ipconfigHAS_PRINTF 0
#define ipconfigHAS_DEBUG_PRINTF 0

#endif
