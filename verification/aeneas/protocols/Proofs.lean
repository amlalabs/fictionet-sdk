import PrefixInt
import QuicVarint
import QuicRules
import PacketNumber
import QpackRules
import QpackTable

#print axioms QuicRules.frame_kind
#print axioms QuicRules.reserved
#print axioms QuicRules.ack_range
#print axioms PacketNumberProofs.byte_refines
#print axioms PacketNumberProofs.read_append
#print axioms PacketNumberProofs.loop_refines
#print axioms PacketNumberProofs.completed
#print axioms PacketNumberProofs.step_refines
#print axioms PacketNumberProofs.read_bound
#print axioms QpackRules.prefix_encode_total
#print axioms QpackRules.prefix_decode_total
#print axioms QpackRules.zero_required_roundtrip
#print axioms QpackRules.zero_required_negative
#print axioms QpackRules.field_prefix
#print axioms QpackRules.literal_spans
#print axioms QpackTableProofs.entry_size
#print axioms QpackTableProofs.eviction
#print axioms QpackTableProofs.capacity_rejected
#print axioms QpackTableProofs.insertion
#print axioms QpackTableProofs.lookup
#print axioms QpackTableProofs.lookup_fields
