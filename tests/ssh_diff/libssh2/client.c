/*
 * An SSH client for tests/ssh_diff.rs, written with libssh2.
 *
 *   client list
 *       prints the algorithms libssh2 runs, one "family name" per line.
 *   client PORT FAMILY NAME
 *       logs in to 127.0.0.1:PORT as guest with the password "secret",
 *       with NAME the only algorithm of FAMILY it offers (kex, hostkey,
 *       cipher, mac or compression; a MAC is tried under aes128-ctr,
 *       which needs one), runs "echo hello" and prints what it printed.
 *   client PORT shell
 *       logs in the same way, asks for a terminal, starts a shell, types
 *       "echo hello" into it and prints what came back.
 */
#include <arpa/inet.h>
#include <libssh2.h>
#include <netinet/in.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/socket.h>
#include <unistd.h>

static void fail(LIBSSH2_SESSION *session, const char *what) {
    char *message = NULL;
    libssh2_session_last_error(session, &message, NULL, 0);
    fprintf(stderr, "%s: %s\n", what, message ? message : "(no message)");
    exit(1);
}

static void list(LIBSSH2_SESSION *session, int method, const char *family) {
    const char **names = NULL;
    int count = libssh2_session_supported_algs(session, method, &names);
    for (int i = 0; i < count; i++)
        printf("%s %s\n", family, names[i]);
    if (count > 0)
        libssh2_free(session, names);
}

static void prefer(LIBSSH2_SESSION *session, int method, const char *name) {
    if (libssh2_session_method_pref(session, method, name) != 0)
        fail(session, name);
}

int main(int argc, char **argv) {
    libssh2_init(0);
    LIBSSH2_SESSION *session = libssh2_session_init();
    if (strcmp(argv[1], "list") == 0) {
        list(session, LIBSSH2_METHOD_KEX, "kex");
        list(session, LIBSSH2_METHOD_HOSTKEY, "hostkey");
        list(session, LIBSSH2_METHOD_CRYPT_CS, "cipher");
        list(session, LIBSSH2_METHOD_MAC_CS, "mac");
        list(session, LIBSSH2_METHOD_COMP_CS, "compression");
        return 0;
    }
    const char *family = argv[2], *name = argv[3];
    int shell = strcmp(family, "shell") == 0;
    if (shell) {
        /* Every algorithm the library prefers. */
    } else if (strcmp(family, "kex") == 0) {
        prefer(session, LIBSSH2_METHOD_KEX, name);
    } else if (strcmp(family, "hostkey") == 0) {
        prefer(session, LIBSSH2_METHOD_HOSTKEY, name);
    } else if (strcmp(family, "cipher") == 0) {
        prefer(session, LIBSSH2_METHOD_CRYPT_CS, name);
        prefer(session, LIBSSH2_METHOD_CRYPT_SC, name);
    } else if (strcmp(family, "mac") == 0) {
        prefer(session, LIBSSH2_METHOD_CRYPT_CS, "aes128-ctr");
        prefer(session, LIBSSH2_METHOD_CRYPT_SC, "aes128-ctr");
        prefer(session, LIBSSH2_METHOD_MAC_CS, name);
        prefer(session, LIBSSH2_METHOD_MAC_SC, name);
    } else if (strcmp(family, "compression") == 0) {
        libssh2_session_flag(session, LIBSSH2_FLAG_COMPRESS, strcmp(name, "none") != 0);
        prefer(session, LIBSSH2_METHOD_COMP_CS, name);
        prefer(session, LIBSSH2_METHOD_COMP_SC, name);
    } else {
        fprintf(stderr, "no family %s\n", family);
        return 2;
    }
    int sock = socket(AF_INET, SOCK_STREAM, 0);
    struct sockaddr_in address = {0};
    address.sin_family = AF_INET;
    address.sin_port = htons((unsigned short)atoi(argv[1]));
    address.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
    if (connect(sock, (struct sockaddr *)&address, sizeof address) != 0) {
        perror("connect");
        return 1;
    }
    libssh2_session_set_timeout(session, 60000);
    if (libssh2_session_handshake(session, sock) != 0)
        fail(session, "handshake");
    if (libssh2_userauth_password(session, "guest", "secret") != 0)
        fail(session, "password");
    LIBSSH2_CHANNEL *channel = libssh2_channel_open_session(session);
    if (channel == NULL)
        fail(session, "session channel");
    if (shell) {
        if (libssh2_channel_request_pty(channel, "xterm") != 0)
            fail(session, "pty");
        if (libssh2_channel_shell(channel) != 0)
            fail(session, "shell");
        if (libssh2_channel_write(channel, "echo hello\n", 11) != 11)
            fail(session, "write");
    } else if (libssh2_channel_exec(channel, "echo hello") != 0) {
        fail(session, "exec");
    }
    char buffer[4096];
    for (;;) {
        ssize_t n = libssh2_channel_read(channel, buffer, sizeof buffer);
        if (n < 0)
            fail(session, "read");
        if (n == 0)
            break;
        fwrite(buffer, 1, (size_t)n, stdout);
    }
    libssh2_channel_close(channel);
    libssh2_channel_free(channel);
    libssh2_session_disconnect(session, "done");
    libssh2_session_free(session);
    close(sock);
    libssh2_exit();
    return 0;
}
