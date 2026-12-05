# Where the IP host departs from, or chooses within, the RFCs

## Reassembly uses fixed storage

- **Does** The host uses a fixed number of reassembly slots and a fixed
  amount of storage per slot. A fragment that needs a new slot is dropped
  when every slot is in use. An incoming fragment cannot evict another
  datagram from a live slot.
- **RFC 1122 section 3.3.2** Specifies the minimum datagram size a host
  must be able to reassemble and discusses memory used by reassembly.
- **Kind** Adds a limit.
- **Why** The configured storage bounds the memory used by incomplete
  datagrams.
- **Goes away** No.
