/*
 * A network on memory from the program's own allocator: fnet_create in
 * place of fnet_layout and fnet_new. The three functions here are malloc,
 * realloc and free, with a header before each block that holds its size
 * and alignment, so the program can check what fnet_destroy gives back.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "fictionet.h"
#include "loopback.h"

#define CHECK(call)                                                              \
    do {                                                                         \
        fnet_err_t e_ = (call);                                                  \
        if (e_ != FNET_OK) {                                                     \
            fprintf(stderr, "%s:%d: %s: %s\n", __FILE__, __LINE__, #call,        \
                    fnet_error_message(e_));                                     \
            return 1;                                                            \
        }                                                                        \
    } while (0)

/* What the allocator knows of itself, and of each block. */
struct heap {
    size_t blocks; /* blocks out */
    size_t left;   /* requests it still grants */
};
struct header {
    size_t size, align;
};

/* malloc aligns for every type of the library, up to max_align_t. */
#define HEADER                                                                   \
    ((sizeof(struct header) + _Alignof(max_align_t) - 1) / _Alignof(max_align_t) \
     * _Alignof(max_align_t))

static struct header *header_of(void *block, size_t size, size_t align) {
    struct header *h = (struct header *)((char *)block - HEADER);
    if (h->size != size || h->align != align) {
        fprintf(stderr, "a block with another size or alignment\n");
        exit(1);
    }
    return h;
}

static void *place(struct header *h, size_t size, size_t align) {
    if (h == NULL) {
        return NULL;
    }
    h->size = size;
    h->align = align;
    return (char *)h + HEADER;
}

static void *heap_alloc(void *user, size_t size, size_t align) {
    struct heap *heap = user;
    if (heap->left == 0 || align > _Alignof(max_align_t) || size > SIZE_MAX - HEADER) {
        return NULL;
    }
    void *block = place(malloc(HEADER + size), size, align);
    if (block != NULL) {
        heap->left--;
        heap->blocks++;
    }
    return block;
}

static void *heap_realloc(void *user, void *block, size_t old_size, size_t new_size,
                          size_t align) {
    struct heap *heap = user;
    struct header *h = header_of(block, old_size, align);
    if (heap->left == 0 || new_size > SIZE_MAX - HEADER) {
        return NULL;
    }
    heap->left--;
    return place(realloc(h, HEADER + new_size), new_size, align);
}

static void heap_free(void *user, void *block, size_t size, size_t align) {
    struct heap *heap = user;
    free(header_of(block, size, align));
    heap->blocks--;
}

/* Leave a packet unacknowledged by dropping it on the wire. */
static void discard(void *user) {
    (void)user;
}

/* One octet per packet. With no acknowledgments, the table that
 * remembers what was sent needs more space. */
static int grow_sent_table(fnet_net_t *net, fnet_device_t device, fnet_tcp_stream_t client,
                           const struct heap *heap, int64_t start) {
    fnet_tcp_options_t options;
    CHECK(fnet_tcp_options(net, client, &options));
    options.nagle = 0;
    CHECK(fnet_tcp_set_options(net, client, &options));
    device.send = discard;
    for (int64_t ms = start; ms < start + 64; ms++) {
        size_t n;
        CHECK(fnet_tcp_send(net, client, (const uint8_t *)"x", 1, &n));
        size_t left = heap->left;
        CHECK(fnet_poll(net, &device, ms * 1000, NULL));
        if (heap->left < left) {
            return 0;
        }
    }
    fprintf(stderr, "no allocation in fnet_poll\n");
    return 1;
}

int main(void) {
    struct heap heap = {.left = SIZE_MAX};
    fnet_allocator_t allocator = {
        .user = &heap,
        .alloc = heap_alloc,
        .realloc = heap_realloc,
        .free = heap_free,
    };
    struct ring ring = {0};
    struct wire wire = {.rx = &ring, .tx = &ring};
    fnet_device_t device = wire_device(&wire);
    fnet_config_t config = example_config(1);
    fnet_capacity_t capacity = {.tcp_sockets = 3};
    fnet_tcp_buffers_t buffers = {.receive_bytes = 2048, .send_bytes = 2048};

    fnet_net_t *net;
    CHECK(fnet_create(&allocator, &config, &capacity, &device, 0, &net));
    size_t requests = SIZE_MAX - heap.left;
    fnet_cidr_t address = {.addr = ipv4(10, 0, 0, 1), .prefix_len = 24};
    CHECK(fnet_set_addresses(net, &address, 1));

    fnet_endpoint_t port7 = {.port = 7};
    fnet_endpoint_t server = {.addr = address.addr, .port = 7};
    fnet_tcp_listener_t listener;
    fnet_tcp_stream_t client, conn = {0};
    CHECK(fnet_listen(net, &port7, 1, &buffers, NULL, &listener));
    CHECK(fnet_connect(net, &server, NULL, &buffers, NULL, &client));

    char got[16] = {0};
    size_t n, sent = 0;
    /* Finish the first transfer, including its ACK, before dropping packets. */
    int64_t ms;
    for (ms = 0; ms < 100; ms++) {
        CHECK(fnet_poll(net, &device, ms * 1000, NULL));
        if (sent == 0 && fnet_accept(net, listener, &conn) == FNET_OK) {
            CHECK(fnet_tcp_send(net, client, (const uint8_t *)"hello", 5, &sent));
        }
        if (sent != 0 && got[0] == 0) {
            fnet_err_t e = fnet_tcp_recv(net, conn, (uint8_t *)got, sizeof got - 1, &n);
            if (e != FNET_ERR_WOULD_BLOCK) {
                CHECK(e);
            }
        }
        if (got[0] != 0) {
            fnet_tcp_status_t status;
            CHECK(fnet_tcp_status(net, client, &status));
            if (status.send_queue == 0) {
                break;
            }
        }
    }
    printf("received: %s\n", got);

    if (ms == 100 || grow_sent_table(net, device, client, &heap, ms + 1)) {
        return 1;
    }
    CHECK(fnet_destroy(&net));

    /* Every request of fnet_create refused once: an error each time, and nothing kept. */
    for (size_t granted = 0; granted < requests && heap.blocks == 0; granted++) {
        heap.left = granted;
        if (fnet_create(&allocator, &config, &capacity, &device, 0, &net) != FNET_ERR_ALLOCATION) {
            fprintf(stderr, "no error after %zu requests\n", granted);
            return 1;
        }
    }
    if (heap.blocks != 0) {
        fprintf(stderr, "%zu blocks did not come back\n", heap.blocks);
        return 1;
    }
    printf("every block came back\n");
    return 0;
}
