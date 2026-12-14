import Mptcp.Spec.colRules.Part5

section

namespace MptcpSpec

/- RFC 8684 §3.7, verbatim:

   When multiple subflows are in use, the data in flight on a subflow
   will likely involve data that is not contiguously part of the
   connection-level stream, since segments will be spread across the
   multiple subflows.  Due to the problems identified above, it is not
   possible to determine what adjustments have been done to the data
   (notably, any changes to the subflow sequence numbering).  Therefore,
   it is not possible to recover the subflow, and the affected subflow
   must be immediately closed with a RST that includes an MP_FAIL option
   (Figure 16), which defines the data sequence number at the start of
   the segment (defined by the Data Sequence Mapping) that had the
   checksum failure.  Note that the MP_FAIL option requires the use of
   the full 64-bit sequence number, even if 32-bit sequence numbers are
   normally in use in the DSS signals on the path.

   A special case is when there is a single subflow and it fails with a
   checksum error.  If it is known that all unacknowledged data in
   flight is contiguous (which will usually be the case with a single
   subflow), an infinite mapping can be applied to the subflow without
   the need to close it first, essentially turning off all further MPTCP
   signaling.  In this case, if a receiver identifies a checksum failure
   when there is only one path, it will send back an MP_FAIL option on
   the subflow-level ACK, referring to the data-level sequence number of
   the start of the segment on which the checksum error was detected.
   The sender will receive this information and, if all unacknowledged
   data in flight is contiguous, will signal an infinite mapping.  This
   infinite mapping will be a DSS option (Section 3.3) on the first new
   packet, containing a Data Sequence Mapping that acts retroactively,
   referring to the start of the subflow sequence number of the most
   recent segment that was known to be delivered intact (i.e., was
   successfully DATA_ACKed).  From that point onward, data can be
   altered by a middlebox without affecting MPTCP, as the data stream is
   equivalent to a regular, legacy TCP session.  While in theory paths
   may only be damaged in one direction -- and the MP_FAIL signal
   affects only one direction of traffic -- for simplicity of
   implementation, the receiver of an MP_FAIL MUST also respond with an
   MP_FAIL in the reverse direction and entirely revert to a regular TCP
   session.
-/
/-- §3.7: MP_FAIL is sent on a RST (multiple subflows, or non-contiguous data)
or on the subflow-level ACK (single subflow, contiguous data). Its DSN is the
DSN at the start of the mapping whose checksum failed. -/
def failSenderOk (seg : SegFlags) (failedMappingDsn : UInt64) : MptcpOption → Prop
  | .fail d => d = failedMappingDsn ∧ senderSegmentOk seg (.fail d)
  | _ => True

/- RFC 8684 §3.7, verbatim:

   A special case is when there is a single subflow and it fails with a
   checksum error.  If it is known that all unacknowledged data in
   flight is contiguous (which will usually be the case with a single
   subflow), an infinite mapping can be applied to the subflow without
   the need to close it first, essentially turning off all further MPTCP
   signaling.  In this case, if a receiver identifies a checksum failure
   when there is only one path, it will send back an MP_FAIL option on
   the subflow-level ACK, referring to the data-level sequence number of
   the start of the segment on which the checksum error was detected.
   The sender will receive this information and, if all unacknowledged
   data in flight is contiguous, will signal an infinite mapping.  This
   infinite mapping will be a DSS option (Section 3.3) on the first new
   packet, containing a Data Sequence Mapping that acts retroactively,
   referring to the start of the subflow sequence number of the most
   recent segment that was known to be delivered intact (i.e., was
   successfully DATA_ACKed).  From that point onward, data can be
   altered by a middlebox without affecting MPTCP, as the data stream is
   equivalent to a regular, legacy TCP session.  While in theory paths
   may only be damaged in one direction -- and the MP_FAIL signal
   affects only one direction of traffic -- for simplicity of
   implementation, the receiver of an MP_FAIL MUST also respond with an
   MP_FAIL in the reverse direction and entirely revert to a regular TCP
   session.
-/
/-- RFC 8684 §3.7: outstanding (subflow position, data position) bindings
form one contiguous interval with a single linear mapping. A hole-free set
of DSNs alone is insufficient: reinjected data may occur in a different
order on the subflow. Repeated copies of the same binding are harmless. -/
def outstandingContiguous : List (Nat × Nat) → Bool
  | [] => true
  | p :: ps =>
    let lo := ps.foldl (fun n q => min n q.1) p.1
    let hi := ps.foldl (fun n q => max n q.1) p.1
    ps.all (fun q => q.1 + p.2 == p.1 + q.2) &&
      (List.range (hi - lo + 1)).all (fun i => (p :: ps).any (fun q => q.1 == lo + i))

/- RFC 8684 §3.7, verbatim:

   A special case is when there is a single subflow and it fails with a
   checksum error.  If it is known that all unacknowledged data in
   flight is contiguous (which will usually be the case with a single
   subflow), an infinite mapping can be applied to the subflow without
   the need to close it first, essentially turning off all further MPTCP
   signaling.  In this case, if a receiver identifies a checksum failure
   when there is only one path, it will send back an MP_FAIL option on
   the subflow-level ACK, referring to the data-level sequence number of
   the start of the segment on which the checksum error was detected.
   The sender will receive this information and, if all unacknowledged
   data in flight is contiguous, will signal an infinite mapping.  This
   infinite mapping will be a DSS option (Section 3.3) on the first new
   packet, containing a Data Sequence Mapping that acts retroactively,
   referring to the start of the subflow sequence number of the most
   recent segment that was known to be delivered intact (i.e., was
   successfully DATA_ACKed).  From that point onward, data can be
   altered by a middlebox without affecting MPTCP, as the data stream is
   equivalent to a regular, legacy TCP session.  While in theory paths
   may only be damaged in one direction -- and the MP_FAIL signal
   affects only one direction of traffic -- for simplicity of
   implementation, the receiver of an MP_FAIL MUST also respond with an
   MP_FAIL in the reverse direction and entirely revert to a regular TCP
   session.
-/
/-- RFC 8684 §3.7: the state determining whether checksum fallback can keep
the current subflow. `outstandingOffsets` lists the unwrapped subflow and data
positions of every unacknowledged data octet in flight on that subflow,
including reinjected data from subflows that have already closed. -/
structure FallbackView where
  activeSubflows : List Nat
  outstandingOffsets : List (Nat × Nat)

/- RFC 8684 §3.7, verbatim:

   A special case is when there is a single subflow and it fails with a
   checksum error.  If it is known that all unacknowledged data in
   flight is contiguous (which will usually be the case with a single
   subflow), an infinite mapping can be applied to the subflow without
   the need to close it first, essentially turning off all further MPTCP
   signaling.  In this case, if a receiver identifies a checksum failure
   when there is only one path, it will send back an MP_FAIL option on
   the subflow-level ACK, referring to the data-level sequence number of
   the start of the segment on which the checksum error was detected.
   The sender will receive this information and, if all unacknowledged
   data in flight is contiguous, will signal an infinite mapping.  This
   infinite mapping will be a DSS option (Section 3.3) on the first new
   packet, containing a Data Sequence Mapping that acts retroactively,
   referring to the start of the subflow sequence number of the most
   recent segment that was known to be delivered intact (i.e., was
   successfully DATA_ACKed).  From that point onward, data can be
   altered by a middlebox without affecting MPTCP, as the data stream is
   equivalent to a regular, legacy TCP session.  While in theory paths
   may only be damaged in one direction -- and the MP_FAIL signal
   affects only one direction of traffic -- for simplicity of
   implementation, the receiver of an MP_FAIL MUST also respond with an
   MP_FAIL in the reverse direction and entirely revert to a regular TCP
   session.
-/
/-- RFC 8684 §3.7: retaining a checksum-failed path requires that it be the
only active subflow and all data in flight be contiguous. -/
def FallbackView.canKeep (v : FallbackView) (subflow : Nat) : Bool :=
  v.activeSubflows == [subflow] && outstandingContiguous v.outstandingOffsets

-- RFC 8684 §3.7: contiguous DSNs in the wrong subflow order cannot fall back.
#guard outstandingContiguous [(1, 100), (2, 101), (1, 100)]
#guard !outstandingContiguous [(1, 101), (2, 100)]
#guard !outstandingContiguous [(1, 100), (3, 102)]

/- RFC 8684 §3.7, verbatim:

   When multiple subflows are in use, the data in flight on a subflow
   will likely involve data that is not contiguously part of the
   connection-level stream, since segments will be spread across the
   multiple subflows.  Due to the problems identified above, it is not
   possible to determine what adjustments have been done to the data
   (notably, any changes to the subflow sequence numbering).  Therefore,
   it is not possible to recover the subflow, and the affected subflow
   must be immediately closed with a RST that includes an MP_FAIL option
   (Figure 16), which defines the data sequence number at the start of
   the segment (defined by the Data Sequence Mapping) that had the
   checksum failure.  Note that the MP_FAIL option requires the use of
   the full 64-bit sequence number, even if 32-bit sequence numbers are
   normally in use in the DSS signals on the path.

   A special case is when there is a single subflow and it fails with a
   checksum error.  If it is known that all unacknowledged data in
   flight is contiguous (which will usually be the case with a single
   subflow), an infinite mapping can be applied to the subflow without
   the need to close it first, essentially turning off all further MPTCP
   signaling.  In this case, if a receiver identifies a checksum failure
   when there is only one path, it will send back an MP_FAIL option on
   the subflow-level ACK, referring to the data-level sequence number of
   the start of the segment on which the checksum error was detected.
   The sender will receive this information and, if all unacknowledged
   data in flight is contiguous, will signal an infinite mapping.  This
   infinite mapping will be a DSS option (Section 3.3) on the first new
   packet, containing a Data Sequence Mapping that acts retroactively,
   referring to the start of the subflow sequence number of the most
   recent segment that was known to be delivered intact (i.e., was
   successfully DATA_ACKed).  From that point onward, data can be
   altered by a middlebox without affecting MPTCP, as the data stream is
   equivalent to a regular, legacy TCP session.  While in theory paths
   may only be damaged in one direction -- and the MP_FAIL signal
   affects only one direction of traffic -- for simplicity of
   implementation, the receiver of an MP_FAIL MUST also respond with an
   MP_FAIL in the reverse direction and entirely revert to a regular TCP
   session.
-/
/-- §3.7: the allowed reactions of a receiver to a DSS checksum failure on a
mapping starting at `dsn`.

* With several subflows, or non-contiguous data in flight: close the subflow
  with a RST that includes MP_FAIL(dsn).
* With a single subflow and contiguous data: send MP_FAIL(dsn) on the
  subflow-level ACK. -/
def ChecksumFailureReply (singleSubflowContiguous : Bool) (dsn : UInt64) (reply : Reply) : Prop :=
  match reply with
  | .rst opts => MptcpOption.fail dsn ∈ opts
  | .segment f opts => singleSubflowContiguous = true ∧ f.ack = true ∧ f.rst = false ∧
      MptcpOption.fail dsn ∈ opts

/- RFC 8684 §3.3.3, verbatim:

   The DATA_FIN is signaled by setting the "F" flag in the DSS option
   (Figure 9) to 1.  A DATA_FIN occupies 1 octet (the final octet) of
   the connection-level sequence space.  Note that the DATA_FIN is
   included in the Data-Level Length but not at the subflow level: for
   example, a segment with a DSN value of 80 and a Data-Level Length of
   11, with DATA_FIN set, would map 10 octets from the subflow into data
   sequence space 80-89, and the DATA_FIN would be DSN 90; therefore,
   this segment, including DATA_FIN, would be acknowledged with a
   DATA_ACK of 91.
-/
/-- RFC 8684 §3.3.1, §3.3.3: one received data-sequence octet. A DATA_FIN
is represented by receipt of its mapping, rather than by a TCP payload byte. -/
structure Reception where
  /-- Offset of the octet in the peer's data sequence space. -/
  offset : Nat
  subflow : Nat
  /-- RFC 8684 §3.7: unwrapped position of the copy on its TCP subflow.
  DSNs need not increase in the order data is sent on a subflow. -/
  subflowOffset : Nat
  /-- The octet was mapped through a finite mapping (DSS or MP_CAPABLE data
  parameters), not through an infinite mapping in effect on the subflow. -/
  finiteMapping : Bool
  deriving DecidableEq, Repr

/- RFC 8684 §3.7, verbatim:

   So far, this section has discussed the loss of MPTCP options, either
   initially or during the course of the connection.  As described in
   Section 3.3, each portion of data for which there is a mapping is
   protected by a checksum, if checksums have been negotiated.  This
   mechanism is used to detect if middleboxes have made any adjustments
   to the payload (added, removed, or changed data).  A checksum will
   fail if the data has been changed in any way.  The use of a checksum
   will also detect whether the length of data on the subflow is
   increased or decreased, and this means the Data Sequence Mapping is
   no longer valid.  The sender no longer knows what subflow-level
   sequence number the receiver is genuinely operating at (the middlebox
   will be faking ACKs in return), and it cannot signal any further
   mappings.  Furthermore, in addition to the possibility of payload
   modifications that are valid at the application layer, it is possible
   that such modifications could be triggered across MPTCP segment
   boundaries, corrupting the data.  Therefore, all data from the start
   of the segment that failed the checksum onward is not trustworthy.

   The receiver of this option MUST discard all data following the data
   sequence number specified.  Failed data MUST NOT be DATA_ACKed and so
   will be retransmitted on other subflows (Section 3.3.6).
-/
/-- §3.7: "The receiver of this option MUST discard all data following the
data sequence number specified. Failed data MUST NOT be DATA_ACKed and so will
be retransmitted on other subflows (Section 3.3.6)." §3.7 also says why: "all
data from the start of the segment that failed the checksum onward is not
trustworthy".

The failed data is what arrived on the failed subflow through its finite
mappings at or after the failed DSN, or physically at or after the failed
mapping's subflow position. The latter also catches later subflow bytes with
earlier DSNs when the stream is not contiguous. Offsets are unwrapped and the
failed data offset is tied to the wire DSN. `receptions` is the receiver's
current data copies, not a log of already-delivered application data.

This is the receiving side of the affected data direction. For a locally
detected checksum error, its IDSN is the peer's IDSN. An MP_FAIL received from
the peer instead names this host's outgoing data direction: it must never
be applied to the unrelated incoming stream using the peer's IDSN. Nor does
it authorize deleting the sender's retained payload: §3.3.2 and §3.3.6 still
require retaining that data for retransmission on other subflows (`MayFree`).

The bound lifts by itself: the same octets resent on another subflow, or
under the infinite mapping that restarts the subflow in the single-subflow case
(§3.7), are other copies and may be kept. -/
def FailedDataDiscarded (peerIdsn failDsn : UInt64) (failedSubflow : Nat)
    (receptions : List Reception) (kept : Reception → Bool)
    (failOffset failedSubflowStart : Nat) : Prop :=
  dsnAt peerIdsn failOffset = failDsn ∧
    ∀ r ∈ receptions, r.subflow = failedSubflow → r.finiteMapping = true →
      (failOffset ≤ r.offset ∨ failedSubflowStart ≤ r.subflowOffset) → kept r = false

/- RFC 8684 §3.7, verbatim:

   The receiver of this option MUST discard all data following the data
   sequence number specified.  Failed data MUST NOT be DATA_ACKed and so
   will be retransmitted on other subflows (Section 3.3.6).
-/
/-- RFC 8684 §3.3.2, §3.7: bytes already covered by the previous cumulative
Data ACK or already delivered to the application remain accepted after their
copies are released. Delivery can precede a delayed Data ACK. Every other
newly accepted data-sequence octet requires a kept copy.
With `DataAckValue`, the Data ACK passes failed data only after replacement
copies arrive; choosing to discard current copies cannot revoke a past ACK. -/
def AcceptedFromKept (receptions : List Reception) (kept : Reception → Bool)
    (accepted : Nat → Prop) (previousAckOffset deliveredPrefix : Nat) : Prop :=
  let retainedBoundary := max previousAckOffset deliveredPrefix
  1 ≤ previousAckOffset ∧ 1 ≤ deliveredPrefix ∧ (∀ k, k < retainedBoundary → accepted k) ∧
    ∀ k, retainedBoundary ≤ k → accepted k →
      ∃ r ∈ receptions, r.offset = k ∧ kept r = true

/- RFC 8684 §3.3.1, verbatim:

   The checksum algorithm used is the standard TCP checksum [RFC0793],
   operating over the data covered by this mapping, along with a
   pseudo-header as shown in Figure 10.
-/
/-- §3.3.1: the assembled mapping bytes come from received TCP payloads,
with every covered subflow position present. The list may be out of order and
contain duplicates; one copy at each position supplies the assembled octet.
No checksum verdict is made merely because some TCP segments are still absent.
`start` is the mapping's unwrapped subflow position. -/
def MappingAssembled (start : Nat) (m : Mapping) (dataFin : Bool)
    (segments : List SegmentView) (assembled : Bytes) : Prop :=
  start % 2 ^ 32 = m.ssn.toNat ∧ assembled.length = subflowLength m dataFin ∧
  ∀ j, j < assembled.length →
    ∃ s ∈ segments, ∃ i, i < s.payload.length ∧ s.relSeq + i = start + j ∧
      s.payload[i]? = assembled[j]?

/- RFC 8684 §3.3.1, verbatim:

   The checksum algorithm used is the standard TCP checksum [RFC0793],
   operating over the data covered by this mapping, along with a
   pseudo-header as shown in Figure 10.
-/
/-- §3.3.1, §3.3.3: accepting an entire finite mapping at connection level requires
complete mapped bytes and a successful checksum when negotiated. A pure
DATA_FIN supplies no payload bytes. Presence errors still require the RST in
`ReplyToChecksumPresence`, and complete checksum failures use
`ChecksumFailureHandled`. Partial acceptance without checksums is separately
permitted by `MappingOctetAcceptedOk`. -/
def MappingAcceptedOk (negotiated : Bool) (start : Nat) (dsn64 : UInt64)
    (m : Mapping) (dataFin : Bool) (segments : List SegmentView)
    (assembled : Bytes) (accepted : Bool) : Prop :=
  accepted = true → m.dataLevelLength ≠ 0 ∧
    m.dsn.low32 = dsn64.toNat % 2 ^ 32 ∧
    (m.dsn.wide = true → m.dsn = .long dsn64) ∧
    MappingAssembled start m dataFin segments assembled ∧
    checksumPresenceOk negotiated m = true ∧
    ∀ cs, m.checksum = some cs → dssChecksumValid dsn64 m.ssn m.dataLevelLength assembled cs

/- RFC 8684 §3.3.1, verbatim:

   The checksum algorithm used is the standard TCP checksum [RFC0793],
   operating over the data covered by this mapping, along with a
   pseudo-header as shown in Figure 10.
-/
/-- RFC 8684 §3.3.1: an arriving mapped payload octet may be accepted before
the rest of its mapping when checksums are disabled. With checksums enabled,
the entire mapping must first verify. `j` is the octet's index in the mapping. -/
def MappingOctetAcceptedOk (negotiated : Bool) (start : Nat) (dsn64 : UInt64)
    (m : Mapping) (dataFin : Bool) (segments : List SegmentView)
    (assembled : Bytes) (j : Nat) (accepted : Bool) : Prop :=
  accepted = true → m.dataLevelLength ≠ 0 ∧ j < subflowLength m dataFin ∧
    m.dsn.low32 = dsn64.toNat % 2 ^ 32 ∧
    (m.dsn.wide = true → m.dsn = .long dsn64) ∧
    start % 2 ^ 32 = m.ssn.toNat ∧ checksumPresenceOk negotiated m = true ∧
    (∃ s ∈ segments, ∃ i, i < s.payload.length ∧ s.relSeq + i = start + j) ∧
    (negotiated = true → MappingAcceptedOk negotiated start dsn64 m dataFin segments assembled true)

/- RFC 8684 §3.7, verbatim:

   So far, this section has discussed the loss of MPTCP options, either
   initially or during the course of the connection.  As described in
   Section 3.3, each portion of data for which there is a mapping is
   protected by a checksum, if checksums have been negotiated.  This
   mechanism is used to detect if middleboxes have made any adjustments
   to the payload (added, removed, or changed data).  A checksum will
   fail if the data has been changed in any way.  The use of a checksum
   will also detect whether the length of data on the subflow is
   increased or decreased, and this means the Data Sequence Mapping is
   no longer valid.  The sender no longer knows what subflow-level
   sequence number the receiver is genuinely operating at (the middlebox
   will be faking ACKs in return), and it cannot signal any further
   mappings.  Furthermore, in addition to the possibility of payload
   modifications that are valid at the application layer, it is possible
   that such modifications could be triggered across MPTCP segment
   boundaries, corrupting the data.  Therefore, all data from the start
   of the segment that failed the checksum onward is not trustworthy.
-/
/-- §3.3.1, §3.7: a complete finite mapping whose checksum does not verify. `received`
is the subflow data the receiver got in the subflow sequence space the mapping
covers (`subflowLength` octets; none for a DATA_FIN not attached to data, whose
checksum covers only the pseudo-header, §3.3.3), and `dsn64` the mapping's full
DSN. "A checksum will fail if the data has been changed in any way." -/
def ChecksumFails (dsn64 : UInt64) (m : Mapping) (received : Bytes) (dataFin : Bool) : Prop :=
  m.dataLevelLength ≠ 0 ∧ received.length = subflowLength m dataFin ∧
    ∃ cs, m.checksum = some cs ∧ ¬ dssChecksumValid dsn64 m.ssn m.dataLevelLength received cs

/- RFC 8684 §3.3.1, verbatim:

   The Data Sequence Mapping also contains a checksum of the data that
   this mapping covers, if the use of checksums has been negotiated at
   the MP_CAPABLE exchange.  Checksums are used to detect if the payload
   has been adjusted in any way by a non-MPTCP-aware middlebox.  If this
   checksum fails, it will trigger a failure of the subflow, or a
   fallback to regular TCP, as documented in Section 3.7, since MPTCP
   can no longer reliably know the subflow sequence space at the
   receiver to build Data Sequence Mappings.  Without checksumming
   enabled, corrupt data may be delivered to the application if a
   middlebox alters segment boundaries, alters content, or does not
   deliver all segments covered by a Data Sequence Mapping.  It is
   therefore RECOMMENDED that checksumming be used, unless it is known
   that the network path contains no such devices.
-/
/- RFC 8684 §3.7, verbatim:

   So far, this section has discussed the loss of MPTCP options, either
   initially or during the course of the connection.  As described in
   Section 3.3, each portion of data for which there is a mapping is
   protected by a checksum, if checksums have been negotiated.  This
   mechanism is used to detect if middleboxes have made any adjustments
   to the payload (added, removed, or changed data).  A checksum will
   fail if the data has been changed in any way.  The use of a checksum
   will also detect whether the length of data on the subflow is
   increased or decreased, and this means the Data Sequence Mapping is
   no longer valid.  The sender no longer knows what subflow-level
   sequence number the receiver is genuinely operating at (the middlebox
   will be faking ACKs in return), and it cannot signal any further
   mappings.  Furthermore, in addition to the possibility of payload
   modifications that are valid at the application layer, it is possible
   that such modifications could be triggered across MPTCP segment
   boundaries, corrupting the data.  Therefore, all data from the start
   of the segment that failed the checksum onward is not trustworthy.

   When multiple subflows are in use, the data in flight on a subflow
   will likely involve data that is not contiguously part of the
   connection-level stream, since segments will be spread across the
   multiple subflows.  Due to the problems identified above, it is not
   possible to determine what adjustments have been done to the data
   (notably, any changes to the subflow sequence numbering).  Therefore,
   it is not possible to recover the subflow, and the affected subflow
   must be immediately closed with a RST that includes an MP_FAIL option
   (Figure 16), which defines the data sequence number at the start of
   the segment (defined by the Data Sequence Mapping) that had the
   checksum failure.  Note that the MP_FAIL option requires the use of
   the full 64-bit sequence number, even if 32-bit sequence numbers are
   normally in use in the DSS signals on the path.

   The receiver of this option MUST discard all data following the data
   sequence number specified.  Failed data MUST NOT be DATA_ACKed and so
   will be retransmitted on other subflows (Section 3.3.6).

   A special case is when there is a single subflow and it fails with a
   checksum error.  If it is known that all unacknowledged data in
   flight is contiguous (which will usually be the case with a single
   subflow), an infinite mapping can be applied to the subflow without
   the need to close it first, essentially turning off all further MPTCP
   signaling.  In this case, if a receiver identifies a checksum failure
   when there is only one path, it will send back an MP_FAIL option on
   the subflow-level ACK, referring to the data-level sequence number of
   the start of the segment on which the checksum error was detected.
   The sender will receive this information and, if all unacknowledged
   data in flight is contiguous, will signal an infinite mapping.  This
   infinite mapping will be a DSS option (Section 3.3) on the first new
   packet, containing a Data Sequence Mapping that acts retroactively,
   referring to the start of the subflow sequence number of the most
   recent segment that was known to be delivered intact (i.e., was
   successfully DATA_ACKed).  From that point onward, data can be
   altered by a middlebox without affecting MPTCP, as the data stream is
   equivalent to a regular, legacy TCP session.  While in theory paths
   may only be damaged in one direction -- and the MP_FAIL signal
   affects only one direction of traffic -- for simplicity of
   implementation, the receiver of an MP_FAIL MUST also respond with an
   MP_FAIL in the reverse direction and entirely revert to a regular TCP
   session.

   In the rare case that the data is not contiguous (which could happen
   when there is only one subflow but it is retransmitting data from a
   subflow that has recently been uncleanly closed), the receiver MUST
   close the subflow with a RST with MP_FAIL.  The receiver MUST discard
   all data that follows the data sequence number specified.  The sender
   MAY attempt to create a new subflow belonging to the same connection
   and, if it chooses to do so, SHOULD immediately place the single
   subflow in single-path mode by setting an infinite Data Sequence
   Mapping.  This mapping will begin from the data-level sequence number
   that was declared in the MP_FAIL.
-/
/-- §3.3.1, §3.7: what a receiver must do when a mapping's checksum fails.
"If this checksum fails, it will trigger a failure of the subflow, or a
fallback to regular TCP, as documented in Section 3.7."

* The data is not trusted: "all data from the start of the segment that failed
  the checksum onward is not trustworthy", and "Failed data MUST NOT be
  DATA_ACKed". Every copy that arrived on this subflow through its finite
  mappings at or after the mapping's DSN is discarded (`FailedDataDiscarded`
  with the mapping's DSN; with `AcceptedFromKept` and `DataAckValue` it is
  never accepted or DATA_ACKed). A receiver therefore cannot accept or
  DATA_ACK a mapping's data before its checksum has verified.
* A reply is sent: with several subflows "the affected subflow must be
  immediately closed with a RST that includes an MP_FAIL option", and with
  non-contiguous data "the receiver MUST close the subflow with a RST with
  MP_FAIL"; with a single subflow and contiguous data "it will send back an
  MP_FAIL option on the subflow-level ACK" (or closes with the RST). The
  MP_FAIL carries the DSN at the start of the mapping (`ChecksumFailureReply`).

`receptions` and `kept` are as in `FailedDataDiscarded`; `reply` is what the
receiver sends on the subflow in response. -/
def ChecksumFailureHandled (peerIdsn dsn64 : UInt64) (m : Mapping) (received : Bytes)
    (subflow : Nat) (receptions : List Reception) (kept : Reception → Bool)
    (state : FallbackView) (reply : Option Reply) (dataFin : Bool)
    (failOffset subflowStart : Nat) (segments : List SegmentView) : Prop :=
  MappingAssembled subflowStart m dataFin segments received →
  ChecksumFails dsn64 m received dataFin →
    FailedDataDiscarded peerIdsn dsn64 subflow receptions kept failOffset subflowStart ∧
    ∃ r, reply = some r ∧ ChecksumFailureReply (state.canKeep subflow) dsn64 r

/- RFC 8684 §3.7, verbatim:

   *  In the case of such an ACK being received on the first subflow
      (i.e., that started with MP_CAPABLE), before any additional
      subflows are added, the implementation MUST drop out of MPTCP mode
      and fall back to regular TCP.  The sender will send one final Data
      Sequence Mapping, with the Data-Level Length value of 0 indicating
      an infinite mapping (to inform the other end in case the path
      drops options in one direction only), and then revert to sending
      data on the single subflow without any MPTCP options.
-/
/-- §3.7: falling back on the first subflow, the sender sends one final DSS
mapping with Data-Level Length 0 (infinite mapping) and then no MPTCP
options. -/
def isInfiniteMapping : MptcpOption → Prop
  | .dss d => ∃ m, d.mapping = some m ∧ m.dataLevelLength = 0
  | _ => False

/- RFC 8684 §3.7, verbatim:

   *  In the case of such an ACK being received on the first subflow
      (i.e., that started with MP_CAPABLE), before any additional
      subflows are added, the implementation MUST drop out of MPTCP mode
      and fall back to regular TCP.  The sender will send one final Data
      Sequence Mapping, with the Data-Level Length value of 0 indicating
      an infinite mapping (to inform the other end in case the path
      drops options in one direction only), and then revert to sending
      data on the single subflow without any MPTCP options.

   A special case is when there is a single subflow and it fails with a
   checksum error.  If it is known that all unacknowledged data in
   flight is contiguous (which will usually be the case with a single
   subflow), an infinite mapping can be applied to the subflow without
   the need to close it first, essentially turning off all further MPTCP
   signaling.  In this case, if a receiver identifies a checksum failure
   when there is only one path, it will send back an MP_FAIL option on
   the subflow-level ACK, referring to the data-level sequence number of
   the start of the segment on which the checksum error was detected.
   The sender will receive this information and, if all unacknowledged
   data in flight is contiguous, will signal an infinite mapping.  This
   infinite mapping will be a DSS option (Section 3.3) on the first new
   packet, containing a Data Sequence Mapping that acts retroactively,
   referring to the start of the subflow sequence number of the most
   recent segment that was known to be delivered intact (i.e., was
   successfully DATA_ACKed).  From that point onward, data can be
   altered by a middlebox without affecting MPTCP, as the data stream is
   equivalent to a regular, legacy TCP session.  While in theory paths
   may only be damaged in one direction -- and the MP_FAIL signal
   affects only one direction of traffic -- for simplicity of
   implementation, the receiver of an MP_FAIL MUST also respond with an
   MP_FAIL in the reverse direction and entirely revert to a regular TCP
   session.
-/
/-- Why a host sends an infinite mapping (§3.7). -/
inductive InfiniteCause where
  /-- An MP_FAIL on the subflow-level ACK, with all unacknowledged data in
  flight contiguous. `intactDsn` and `intactSsn` start the most recent segment
  known to be delivered intact (DATA_ACKed). -/
  | failContiguous (intactDsn : UInt64) (intactSsn : UInt32)
  /-- After a RST with MP_FAIL(failDsn), on the one remaining subflow. -/
  | failNonContiguous (failDsn : UInt64)
  /-- An ACK for data without a Data ACK on the first subflow. -/
  | noDataAck
  deriving DecidableEq, Repr

/- RFC 8684 §3.7, verbatim:

   A special case is when there is a single subflow and it fails with a
   checksum error.  If it is known that all unacknowledged data in
   flight is contiguous (which will usually be the case with a single
   subflow), an infinite mapping can be applied to the subflow without
   the need to close it first, essentially turning off all further MPTCP
   signaling.  In this case, if a receiver identifies a checksum failure
   when there is only one path, it will send back an MP_FAIL option on
   the subflow-level ACK, referring to the data-level sequence number of
   the start of the segment on which the checksum error was detected.
   The sender will receive this information and, if all unacknowledged
   data in flight is contiguous, will signal an infinite mapping.  This
   infinite mapping will be a DSS option (Section 3.3) on the first new
   packet, containing a Data Sequence Mapping that acts retroactively,
   referring to the start of the subflow sequence number of the most
   recent segment that was known to be delivered intact (i.e., was
   successfully DATA_ACKed).  From that point onward, data can be
   altered by a middlebox without affecting MPTCP, as the data stream is
   equivalent to a regular, legacy TCP session.  While in theory paths
   may only be damaged in one direction -- and the MP_FAIL signal
   affects only one direction of traffic -- for simplicity of
   implementation, the receiver of an MP_FAIL MUST also respond with an
   MP_FAIL in the reverse direction and entirely revert to a regular TCP
   session.

   In the rare case that the data is not contiguous (which could happen
   when there is only one subflow but it is retransmitting data from a
   subflow that has recently been uncleanly closed), the receiver MUST
   close the subflow with a RST with MP_FAIL.  The receiver MUST discard
   all data that follows the data sequence number specified.  The sender
   MAY attempt to create a new subflow belonging to the same connection
   and, if it chooses to do so, SHOULD immediately place the single
   subflow in single-path mode by setting an infinite Data Sequence
   Mapping.  This mapping will begin from the data-level sequence number
   that was declared in the MP_FAIL.
-/
/-- §3.7: what an infinite mapping states.

* Data-Level Length 0 and checksum 0 (§3.3.1), the checksum present iff
  checksums were negotiated (§3.3).
* Contiguous MP_FAIL case: it "acts retroactively, referring to the start of
  the subflow sequence number of the most recent segment that was known to be
  delivered intact (i.e., was successfully DATA_ACKed)".
* Non-contiguous case: "This mapping will begin from the data-level sequence
  number that was declared in the MP_FAIL."
* Every case: its start keeps the binding of any finite mapping already
  declared on the subflow that covers that subflow sequence number (§3.3.1, a
  mapping is fixed). -/
def InfiniteMappingOk (negotiated : Bool) (history : List Declared) (cause : InfiniteCause)
    (dsn64 : UInt64) (m : Mapping) (subflowOffset : Nat) : Prop :=
  m.dataLevelLength = 0 ∧ checksumPresenceOk negotiated m = true ∧
  subflowOffset % 2 ^ 32 = m.ssn.toNat ∧ (∀ h ∈ history, h.wellFormed) ∧
  (∀ cs, m.checksum = some cs → cs = 0) ∧
  m.dsn.low32 = dsn64.toNat % 2 ^ 32 ∧ (m.dsn.wide = true → m.dsn = .long dsn64) ∧
  (∀ h ∈ history, h.dataLevelLength ≠ 0 → h.covers subflowOffset →
    dsn64 = h.dsn64 + UInt64.ofNat (subflowOffset - h.subflowOffset)) ∧
  (match cause with
   | .failContiguous d s => dsn64 = d ∧ m.ssn = s
   | .failNonContiguous d => dsn64 = d
   | .noDataAck => True)

/- RFC 8684 §3.7, verbatim:

   After a sender signals an infinite mapping, it MUST only use subflow
   ACKs to clear its send buffer.  This is because Data ACKs may become
   misaligned with the subflow ACKs when middleboxes insert or delete
   data.  The receiver SHOULD stop generating Data ACKs after it
   receives an infinite mapping.
-/
/-- §3.7: "The receiver SHOULD stop generating Data ACKs after it receives an
infinite mapping." `after` is the MPTCP options of every segment the host
sends once it has received one. -/
def NoDataAckAfterInfinite (after : List (List MptcpOption)) : Prop :=
  ∀ opts ∈ after, ∀ d, MptcpOption.dss d ∈ opts → d.dataAck = none

/- RFC 8684 §3.7, verbatim:

   When a connection has fallen back with an infinite mapping, only one
   subflow can send data; otherwise, the receiver would not know how to
   reorder the data.  In practice, this means that all MPTCP subflows
   will have to be terminated except one.  Once MPTCP falls back to
   regular TCP, it MUST NOT revert to MPTCP later in the connection.
-/
/-- §3.7: "When a connection has fallen back with an infinite mapping, only one
subflow can send data". `dataSubflows` lists the subflow of every data segment
the host sends after its infinite mapping. -/
def SingleSendingSubflow (dataSubflows : List Nat) : Prop :=
  ∀ a ∈ dataSubflows, ∀ b ∈ dataSubflows, a = b

/- RFC 8684 §3.7, verbatim:

   When a connection has fallen back with an infinite mapping, only one
   subflow can send data; otherwise, the receiver would not know how to
   reorder the data.  In practice, this means that all MPTCP subflows
   will have to be terminated except one.  Once MPTCP falls back to
   regular TCP, it MUST NOT revert to MPTCP later in the connection.
-/
/-- RFC 8684 §3.7: after the final infinite mapping, subsequent new data uses
that subflow alone and no further MPTCP options are sent. `later` excludes
retransmitted copies of the final infinite-mapping segment. This applies to
every infinite-mapping cause, including recovery on a new single subflow
after a non-contiguous failure. -/
def InfiniteFallbackOk (on : Nat) (later : List (Nat × SegmentView × List MptcpOption)) : Prop :=
  ∀ s ∈ later, (s.2.1.payload ≠ [] → s.1 = on) ∧ s.2.2 = []

/- RFC 8684 §3.7, verbatim:

   A special case is when there is a single subflow and it fails with a
   checksum error.  If it is known that all unacknowledged data in
   flight is contiguous (which will usually be the case with a single
   subflow), an infinite mapping can be applied to the subflow without
   the need to close it first, essentially turning off all further MPTCP
   signaling.  In this case, if a receiver identifies a checksum failure
   when there is only one path, it will send back an MP_FAIL option on
   the subflow-level ACK, referring to the data-level sequence number of
   the start of the segment on which the checksum error was detected.
   The sender will receive this information and, if all unacknowledged
   data in flight is contiguous, will signal an infinite mapping.  This
   infinite mapping will be a DSS option (Section 3.3) on the first new
   packet, containing a Data Sequence Mapping that acts retroactively,
   referring to the start of the subflow sequence number of the most
   recent segment that was known to be delivered intact (i.e., was
   successfully DATA_ACKed).  From that point onward, data can be
   altered by a middlebox without affecting MPTCP, as the data stream is
   equivalent to a regular, legacy TCP session.  While in theory paths
   may only be damaged in one direction -- and the MP_FAIL signal
   affects only one direction of traffic -- for simplicity of
   implementation, the receiver of an MP_FAIL MUST also respond with an
   MP_FAIL in the reverse direction and entirely revert to a regular TCP
   session.

   When a connection has fallen back with an infinite mapping, only one
   subflow can send data; otherwise, the receiver would not know how to
   reorder the data.  In practice, this means that all MPTCP subflows
   will have to be terminated except one.  Once MPTCP falls back to
   regular TCP, it MUST NOT revert to MPTCP later in the connection.
-/
/-- §3.7: "the receiver of an MP_FAIL MUST also respond with an MP_FAIL in the
reverse direction and entirely revert to a regular TCP session". `received`
is the segment that carried the MP_FAIL (on the subflow-level ACK, not a RST);
`after` is every new segment the host sends on the connection from then on
(retransmitted copies do not delay the first new packet). They
are a first part, each segment of which carries only MP_FAIL and the infinite
mapping (which the host, as data sender with contiguous data in flight, "will
signal" on "the first new packet"), with at least one MP_FAIL; then segments
with no MPTCP option at all. Where the data in flight is not contiguous the
MP_FAIL goes on a RST that closes the subflow, and a RST may carry its
MP_TCPRST reason (§3.6). The RFC does not fix the DSN of the reply
MP_FAIL. A host that sent an MP_FAIL of its own for a checksum failure it
detected still answers the one it receives. `reverted` is whether the host
had already reverted to regular TCP when the segment arrived; then it stays
there: "Once MPTCP falls back to regular TCP, it MUST NOT revert to MPTCP
later in the connection", so it sends no option. -/
def MustAnswerFail (received : Reply) (state : FallbackView) (after : List (List MptcpOption))
    (reverted : Bool) : Prop :=
  match received with
  | .segment _ opts =>
    (∃ d, MptcpOption.fail d ∈ opts) →
      if reverted = true then NoOptionsAfterFallback after else
      ∃ pre post, after = pre ++ post ∧
        (∃ o ∈ pre, ∃ d, MptcpOption.fail d ∈ o) ∧
        (∀ o ∈ pre, o ≠ [] ∧
          ∀ x ∈ o, (∃ d, x = .fail d) ∨ isInfiniteMapping x ∨ ∃ t reason, x = .tcpRst t reason) ∧
        (outstandingContiguous state.outstandingOffsets = true → ∃ first rest, pre = first :: rest ∧
          ∃ x ∈ first, isInfiniteMapping x) ∧
        NoOptionsAfterFallback post
  | .rst _ => True

/- RFC 8684 §3.3.2, verbatim:

   The Data ACK MAY be included in all segments; however, optimizations
   SHOULD be considered in more advanced implementations, where the Data
   ACK is present in segments only when the Data ACK value advances, and
   this behavior MUST be treated as valid.  This behavior ensures that
   the send buffer is freed, while reducing overhead when the data
   transfer is unidirectional.
-/
/- RFC 8684 §3.7, verbatim:

   *  A sender MUST include a DSS option with Data Sequence Mapping in
      every segment until one of the sent segments has been acknowledged
      with a DSS option containing a Data ACK.  Upon reception of the
      acknowledgment, the sender has the confirmation that the DSS
      option passes in both directions and may choose to send fewer DSS
      options than once per segment.

   *  If, however, an ACK is received for data (not just for the SYN)
      without a DSS option containing a Data ACK, the sender determines
      that the path is not MPTCP capable.  In the case of this occurring
      on an additional subflow (i.e., one started with MP_JOIN), the
      host MUST close the subflow with a RST, which SHOULD contain an
      MP_TCPRST option (Section 3.6) with a "Middlebox interference"
      reason code.

   *  In the case of such an ACK being received on the first subflow
      (i.e., that started with MP_CAPABLE), before any additional
      subflows are added, the implementation MUST drop out of MPTCP mode
      and fall back to regular TCP.  The sender will send one final Data
      Sequence Mapping, with the Data-Level Length value of 0 indicating
      an infinite mapping (to inform the other end in case the path
      drops options in one direction only), and then revert to sending
      data on the single subflow without any MPTCP options.
-/
/-- §3.7: an ACK for data (not just the SYN) arriving without a DSS Data ACK
means the path is not MPTCP capable, in the corner case §3.7 sets up: the
sender includes a mapping in every segment "until one of the sent segments has
been acknowledged with a DSS option containing a Data ACK. Upon reception of
the acknowledgment, the sender has the confirmation that the DSS option passes
in both directions". `dataAckSeen` is whether such an acknowledgment has
arrived on the subflow.

* Once it has, §3.3.2 governs: the Data ACK may be "present in segments only
  when the Data ACK value advances, and this behavior MUST be treated as
  valid". An ACK without a Data ACK then triggers no reaction (`r = none`):
  no RST and no fallback for that reason.

Before it has:

* On an MP_JOIN subflow: "the host MUST close the subflow with a RST, which
  SHOULD contain an MP_TCPRST option (Section 3.6) with a 'Middlebox
  interference' reason code" (`RstReasonOk`).
* On the first subflow, "before any additional subflows are added, the
  implementation MUST drop out of MPTCP mode and fall back to regular TCP. The
  sender will send one final Data Sequence Mapping, with the Data-Level Length
  value of 0 ... and then revert to sending data on the single subflow without
  any MPTCP options."
* On the first subflow once other subflows exist, §3.7 gives no reaction. -/
inductive NoDataAckReaction where
  | resetSubflow (opts : List MptcpOption)
  | fallBack (finalDss : MptcpOption)
  deriving Repr

def ReactToAckWithoutDataAck (dataAckSeen isJoinSubflow otherSubflows : Bool)
    (r : Option NoDataAckReaction) (after : List (List MptcpOption)) (fallenBack : Bool) : Prop :=
  if dataAckSeen = true then r = none
  else if isJoinSubflow = true then
    match r with
    | some (.resetSubflow opts) => RstReasonOk fallenBack .middleboxInterference opts
    | _ => False
  else if otherSubflows = false then
    match r with
    | some (.fallBack d) => isInfiniteMapping d ∧ NoOptionsAfterFallback after
    | _ => False
  else True

/-! ## Error table (§3.8) -/

/- RFC 8684 §3.8, verbatim:

   The following list covers possible errors and the appropriate MPTCP
   behavior:

   *  Unknown token in MP_JOIN (or HMAC failure in MP_JOIN ACK, or
      missing MP_JOIN in SYN/ACK response): send RST (analogous to TCP's
      behavior on an unknown port)

   *  DSN out of window (during normal operation): drop the data; do not
      send Data ACKs

   *  Remove request for unknown Address ID: silently ignore
-/
/-- §3.8: the required reactions it lists.

* Unknown token in MP_JOIN, HMAC failure in the MP_JOIN ACK, or missing
  MP_JOIN in the SYN/ACK: send RST (`ResponderJoinReply`, `InitiatorJoinAck`,
  `ResponderJoinFinal`).
* DSN out of window: drop the data, send no Data ACK (`dsnInWindow`,
  `AcceptOctetOk`, `OutOfWindowReplyOk`).
* Remove request for an unknown Address ID: silently ignore (`removedIds`). -/
inductive ErrorCase where
  | joinUnknownToken
  | joinHmacFailure
  | joinMissingInSynAck
  | dsnOutOfWindow
  | removeUnknownAddrId
  deriving DecidableEq, Repr

inductive Reaction where
  | sendRst
  | dropNoDataAck
  | ignore
  deriving DecidableEq, Repr

def requiredReaction : ErrorCase → Reaction
  | .joinUnknownToken | .joinHmacFailure | .joinMissingInSynAck => .sendRst
  | .dsnOutOfWindow => .dropNoDataAck
  | .removeUnknownAddrId => .ignore

end MptcpSpec

end
