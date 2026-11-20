import TcpEngineRefines.DecorateFlags

/-! # One step of `enqueue`: a segment handed to IP

Step 5 of the TCP completion plan (the trunk). `TcpSpec.enqueue` folds the
effects of a transition into the engine's queues; a segment becomes an IP
send request with the connection's ports, its DiffServ, TTL and source
route, fragmentation forbidden, the path MTU limit of the outstanding entry
it starts (a path MTU probe, RFC 1191 and RFC 8201) or else the path MTU,
and ECT on a first transmission of new data while ECN is in use (RFC 3168
section 6.1.2). The translated `rules::queue_segment` does the same with
`find_start`, `get` and `new_data`.

`queue_segment_spec` proves it, for a queue with a free place. The path
MTU values fit the 32-bit field the engine writes (`mtu`, `probes`).
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_tcp fictionet_core

namespace TcpEngineRefines

variable {B S : Type} {SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER : Usize}

/-- The spec's send request for segment `p` (`TcpSpec.enqueue`'s step), on
the connection `pair`, from the TCB before the event and the TCB after it. -/
def packetOf (pair : TcpSpec.SocketPair) (before t : TcpSpec.Tcb) (p : TcpSpec.Segment) :
    TcpSpec.IpOutput :=
  let p := { p with header := { p.header with
    srcPort := pair.localSocket.port, dstPort := pair.remoteSocket.port } }
  .send {
    pair := pair, segment := p,
    diffserv := t.diffserv, ttl := t.ttl, sourceRoute := t.sourceRoute,
    dontFragment := true,
    pathMtuLimit := ((t.outstanding.find? (fun s => TcpSpec.wireSeq s.start == p.seq)).bind
      (fun s => s.probeMtu)).getD t.pathMtu,
    ecn := if t.ecnActive && TcpSpec.newData before t p then 2 else 0 }

theorem byte_eq (x : U8) (y : UInt8) (h : x.val = y.toNat) : byte x = y := by
  unfold byte
  rw [h]
  exact UInt8.ofNat_toNat

theorem cast32_val (x : U64) (h : x.val < 2 ^ 32) : (UScalar.cast .U32 x : U32).val = x.val := by
  rw [UScalar.cast_val_eq]
  simp only [UScalarTy.numBits]
  exact Nat.mod_eq_of_lt h

/-- RFC 1191 and RFC 8201: `path_limit` is the spec's path MTU limit for a
segment starting at `w`: the probe size of the first outstanding entry
starting there, or else the path MTU. -/
theorem path_limit_spec (W : World B S)
    (s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) {t : TcpSpec.Tcb}
    (r : TcbRel s.tcb t) {base : Int} {text : List UInt8}
    {live : List (UInt32 × TcpSpec.Tick × Int)} (v : SentView s.sent base text t.outstanding live)
    (rise : t.outstanding.Pairwise (fun a b => a.start < b.start))
    (probes : ∀ e ∈ t.outstanding, ∀ m, e.probeMtu = some m → m < 2 ^ 32)
    (mtu : t.pathMtu < 2 ^ 32) (w : U32) :
    ∃ limit : U64, rules.TcpConnection.path_limit W.asRef W.asMut W.clone W.services s w = ok limit ∧
      limit.val = ((t.outstanding.find? (fun s => TcpSpec.wireSeq s.start == seq w)).bind
        (fun s => s.probeMtu)).getD t.pathMtu ∧ limit.val < 2 ^ 32 := by
  have pm : s.tcb.path_mtu.val = t.pathMtu := r.pathMtu
  obtain ⟨o, ho, hmatch⟩ := find_start_entry v rise w
  unfold rules.TcpConnection.path_limit
  simp only [ho, bind_ok]
  cases o with
  | none =>
    simp only at hmatch
    refine ⟨s.tcb.path_mtu, rfl, ?_, by omega⟩
    rw [hmatch]
    exact pm
  | some j =>
    obtain ⟨e, sp, he, hf, rel⟩ := hmatch
    have mem : sp ∈ t.outstanding := List.mem_of_find?_eq_some hf
    simp only [he, bind_ok, hf, Option.bind_some]
    have pmtu := rel.probeMtu
    cases hp : e.probe_mtu with
    | none =>
      rw [hp] at pmtu
      simp only [Option.map_none] at pmtu
      rw [← pmtu]
      exact ⟨s.tcb.path_mtu, rfl, pm, by omega⟩
    | some m =>
      rw [hp] at pmtu
      simp only [Option.map_some] at pmtu
      rw [← pmtu]
      exact ⟨m, rfl, rfl, probes sp mem m.val pmtu.symm⟩

/-- RFC 9293 section 3.9.1.2, RFC 1191, RFC 8201 and RFC 3168 section 6.1:
the translated `queue_segment` appends to the IP queue the spec's send
request for the segment (`packetOf`, one step of `TcpSpec.enqueue`), for a
queue with a free place. It reads the TCB after the event (`TcbRel`), the
before-event fields (`BeforeRel`) and the retransmission queue (`SentView`,
starts rising). -/
theorem queue_segment_spec (W : World B S)
    (s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    {base0 base : Int} {text0 text : List UInt8} {b : rules.Before} {before t : TcpSpec.Tcb}
    (r : TcbRel s.tcb t) (br : BeforeRel base0 text0 b before)
    {live : List (UInt32 × TcpSpec.Tick × Int)}
    (v : SentView s.sent base text t.outstanding live)
    (rise : t.outstanding.Pairwise (fun a b => a.start < b.start))
    {xs : List (types.IpOutput B)} (hip : QueueProofs.Holds s.ip xs) (room : xs.length < IPQ.val)
    (p : types.Segment B) (exact : PayloadExact W.view p.payload)
    (mtu : t.pathMtu < 2 ^ 32)
    (probes : ∀ e ∈ t.outstanding, ∀ m, e.probeMtu = some m → m < 2 ^ 32) :
    ∃ q o, rules.TcpConnection.queue_segment W.asRef W.asMut W.clone W.services s b p =
        ok { s with ip := q } ∧
      QueueProofs.Holds q (xs ++ [o]) ∧
      ipOutput W.view W.pair o = packetOf W.pair before t (segment W.view p) := by
  have nd := new_data_spec W s br v rise p exact
  obtain ⟨limit, hl, hlv, hlt⟩ := path_limit_spec W s r v rise probes mtu p.seq
  obtain ⟨res, q', hpush, hq⟩ := QueueProofs.push_spec s.ip xs hip
    (types.IpOutput.Send
      { segment := p, diffserv := s.tcb.diffserv, ttl := s.tcb.ttl,
        source_route := s.tcb.source_route,
        ecn := if s.tcb.ecn_active && TcpSpec.newData before t (segment W.view p) then 2#u8
          else 0#u8,
        path_mtu_limit := UScalar.cast .U32 limit })
  rcases hq with ⟨-, -, hq'⟩ | ⟨full, -, -⟩
  swap
  · omega
  refine ⟨q', _, ?_, hq', ?_⟩
  · unfold rules.TcpConnection.queue_segment
    simp only [hl, nd, bind_ok, lift]
    rw [show (if s.tcb.ecn_active = true then
          (if TcpSpec.newData before t (segment W.view p) = true then (ok 2#u8 : Result U8)
            else ok 0#u8)
        else ok 0#u8) =
        ok (if s.tcb.ecn_active && TcpSpec.newData before t (segment W.view p) then 2#u8
          else 0#u8) by
      cases s.tcb.ecn_active <;> cases TcpSpec.newData before t (segment W.view p) <;> rfl]
    simp only [bind_ok, hpush]
    rfl
  · simp only [ipOutput, packetOf]
    have ea : s.tcb.ecn_active = t.ecnActive := r.ecnActive
    congr 1
    simp only [TcpSpec.Outgoing.mk.injEq, true_and]
    refine ⟨byte_eq _ _ r.diffserv, byte_eq _ _ r.ttl, r.sourceRoute, ?_, ?_⟩
    · rw [ea]
      show (if (t.ecnActive && TcpSpec.newData before t (segment W.view p)) = true then 2#u8
          else 0#u8).val = if (t.ecnActive && TcpSpec.newData before t (segment W.view p)) = true
          then 2 else 0
      split <;> rfl
    · rw [cast32_val limit hlt, hlv]
      rfl

#print axioms path_limit_spec
#print axioms queue_segment_spec

end TcpEngineRefines
