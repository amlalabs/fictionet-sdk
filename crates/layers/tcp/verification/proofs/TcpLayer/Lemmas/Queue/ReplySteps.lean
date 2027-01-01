import RfcFormTcpCalls.OldestTo
import TcpLayer.Lemmas.Queue.QueuedBytes
import TcpLayer.Lemmas.Queue.WriteOwed
import TcpLayer.Lemmas.Timers.Reset.SendOfOwedFields

/-! # The steps that take a queued reply

One of them sends it, one gives it up because the layer below refused it. The
datagram that `send_of_owed` asks for is the one the text names for either. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace TcpLayerTopInv

/-- The queued reply is sent at `t`. -/
def replySent (t : Nat) : QueuedReply → CallsEv Msg
  | .reply a diffserv seg bs => .sendReply t a diffserv seg bs
  | .conn src dst tx more => .sendConnReply t src dst tx more

/-- The layer below refused the queued reply at `t`. -/
def replyUnsent (t : Nat) (why : IpRefusal) : QueuedReply → CallsEv Msg
  | .reply a diffserv seg bs => .unsentReply t a diffserv seg bs why
  | .conn src dst tx more => .unsentConnReply t src dst tx more why

/-- What the queued reply hands down. -/
def replyDown : QueuedReply → Down
  | .reply a diffserv _ bs => .reply a.destination a.source diffserv bs
  | .conn src dst tx more => .conn src dst (.segment tx.bytes tx.ect tx.dontFragment more)

/-- The octets of the queued reply. -/
def replyOctets : QueuedReply → Bytes
  | .reply _ _ _ bs => bs
  | .conn _ _ tx _ => tx.bytes

theorem owedStep_replySent {t : Nat} {entry : QueuedReply} {rest : List QueuedReply}
    {ost : OwedState} (first : takeOldestTo entry.way ost.replies = some (entry, rest)) :
    owedStep ost (replySent t entry) = some { ost with replies := rest } := by
  cases entry <;> simp only [QueuedReply.way] at first <;> simp [HostCalls.owedStep, replySent, first]

theorem owedStep_replyUnsent (t : Nat) (why : IpRefusal) (entry : QueuedReply) (ost : OwedState) :
    owedStep ost (replyUnsent t why entry) = owedStep ost (replySent t entry) := by
  cases entry <;> rfl

variable {o : Owed} {entry : QueuedReply} {rq : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading}

/-- The datagram asked for is the queued reply's. -/
theorem OwedItemMatches.request_reads (matched : OwedItemMatches o entry)
    (request : send_of_owed o (TcpEffect.wireLen o) = ok rq) :
    tcpReading.down (.request rq) (replyDown entry) := by
  obtain ⟨source, destination, protocol, bare, tos, hop, whole, size⟩ :=
    TcpLayerTopTimersReset.send_of_owed_fields o _ ((wireLen_le o).trans (by decide)) rq request
  cases entry with
  | reply a diffserv seg bs =>
    exact ⟨source.trans matched.destination.symm, destination.trans matched.source.symm, protocol, bare,
      tos ▸ matched.tos, size.trans matched.reply_bytes_length.symm⟩
  | conn src dst tx more =>
    refine ⟨source.trans matched.source.symm, destination.trans matched.destination.symm, protocol,
      bare, ?_, ?_, fun v set_ => matched.ttl v (hop ▸ set_), ?_, size.trans matched.conn_bytes_length.symm⟩
    · rw [matched.dont_fragment, whole]; rfl
    · rw [tos, matched.tos, Nat.mul_div_cancel_left _ (by decide)]
    · rw [tos]; exact matched.ect.symm

/-- So is the datagram handed down with the reply's octets. -/
theorem OwedItemMatches.unit_reads (matched : OwedItemMatches o entry)
    (request : send_of_owed o (TcpEffect.wireLen o) = ok rq) {octets : List U8}
    (size : octets.length = (TcpEffect.wireLen o).val) (same : tcpOcts octets = replyOctets entry) :
    tcpReading.down (.unit rq octets) (replyDown entry) := by
  have reads := matched.request_reads request
  have long : octets.length = (replyOctets entry).length := by
    cases entry with
    | reply => exact size.trans matched.reply_bytes_length.symm
    | conn => exact size.trans matched.conn_bytes_length.symm
  cases entry with
  | reply => exact ⟨reads.1, reads.2.1, reads.2.2.1, reads.2.2.2.1, reads.2.2.2.2.1, reads.2.2.2.2.2.trans long.symm, same⟩
  | conn =>
    obtain ⟨source, destination, protocol, bare, whole, diffserv, ttl, ect, length_⟩ := reads
    exact ⟨source, destination, protocol, bare, whole, diffserv, ttl, ect, length_.trans long.symm, same⟩

/-- A segment with the reply's fields has the reply's octets. -/
theorem OwedItemMatches.octets_eq (matched : OwedItemMatches o entry) {r : Segment}
    (source : r.header.srcPort = UInt16.ofNat o.ends.local_port.val)
    (destination : r.header.dstPort = UInt16.ofNat o.ends.remote_port.val)
    (seq : r.header.seq = UInt32.ofNat o.seq.val) (ack : r.header.ack = UInt32.ofNat o.ack.val)
    (flags : r.header.flags = Flags.ofNat o.flags.val) (window : r.header.window = 0)
    (urgent : r.header.urgent = 0) (options : r.options = owedOptions o) (text : r.data = []) :
    TcpProtoSpec.WireRoundTrip.encode (TcpSegmentRfc.netOf o.ends.network) r = replyOctets entry := by
  rw [netOf_eq]
  cases entry with
  | reply =>
    exact (TcpLayerTopTimersReset.encode_eq_of_fields _ r _ (source.trans matched.source_port.symm)
      (destination.trans matched.destination_port.symm) (seq.trans matched.sequence.symm)
      (ack.trans matched.acknowledgment.symm) (flags.trans matched.flags.symm)
      (window.trans matched.window.symm) (urgent.trans matched.urgent.symm)
      (options.trans matched.options.symm) (text.trans matched.payload.symm)).trans
      matched.bytes.symm
  | conn =>
    exact (TcpLayerTopTimersReset.encode_eq_of_fields _ r _ (source.trans matched.source_port.symm)
      (destination.trans matched.destination_port.symm) (seq.trans matched.sequence.symm)
      (ack.trans matched.acknowledgment.symm) (flags.trans matched.flags.symm)
      (window.trans matched.window.symm) (urgent.trans matched.urgent.symm)
      (options.trans (OwedConnMatches.options_owed matched).symm)
      (text.trans matched.payload.symm)).trans matched.bytes.symm

end TcpLayerTopInv
