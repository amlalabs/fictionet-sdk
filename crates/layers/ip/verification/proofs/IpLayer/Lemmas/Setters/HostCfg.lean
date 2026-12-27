import IpLayer.Lemmas.Reconfig.Ipv4
import IpLayer.Lemmas.V4.Refused

/-! # What IP's state keeps when its loopback or reassembly time-out setting changes

`Ip::set_loopback` and `Ip::set_reassembly_timeout_ms` change only `loopback` and
`reassembly_timeout_ms` of IP's configuration. The host `rfc/ip` reads from it then differs only
in `rejectOwnSource4` and the reassembly timers: its addresses, gateways, MTUs and routes are the
same, so a first hop (`firstHop_setHost`), a route cache update (`cacheAfterSend_setHost`), an owed
frame (`owedFrameOk_setHost`) and the reassembly table's invariant (`reasmInv_setHost`) carry over.
An IPv4 reassembly's time-out rule is shown again for the new host from the reassembly table's
invariant (`v4Expirable_of_reasmInv`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerSend IpLayerQueue IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host IpLayerV4

set_option autoImplicit false

namespace IpLayerSetters

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- A first hop does not depend on the loopback or reassembly time-out setting. -/
theorem firstHop_setHost (c : Config) (b : Bool) (ms : U64) (e4 : List Cidr4) (e6 : Addresses6)
    (g4 : List U32) (g6 : List U128) (st : HostPaths) (k : PathKey) (hop : List UInt8) :
    FirstHop (hostOf { c with loopback := b, reassembly_timeout_ms := ms } e4 e6 g4 g6) st k hop ↔
      FirstHop (hostOf c e4 e6 g4 g6) st k hop := by
  constructor
  · intro h
    cases h with
    | onLink here => exact .onLink here
    | cached e remote found stands usable legal => exact .cached e remote found stands usable legal
    | byDefault _ remote noEntry listed usable legal => exact .byDefault _ remote noEntry listed usable legal
  · intro h
    cases h with
    | onLink here => exact .onLink here
    | cached e remote found stands usable legal => exact .cached e remote found stands usable legal
    | byDefault _ remote noEntry listed usable legal => exact .byDefault _ remote noEntry listed usable legal

/-- A route cache update does not depend on the loopback or reassembly time-out setting. -/
theorem cacheAfterSend_setHost (c : Config) (b : Bool) (ms : U64) (e4 : List Cidr4)
    (e6 : Addresses6) (g4 : List U32) (g6 : List U128) :
    CacheAfterSend (hostOf { c with loopback := b, reassembly_timeout_ms := ms } e4 e6 g4 g6) =
      CacheAfterSend (hostOf c e4 e6 g4 g6) := rfl

/-- An owed frame stays ready for `Step.out` when the loopback or reassembly time-out setting
changes. -/
theorem owedFrameOk_setHost (c : Config) (b : Bool) (ms : U64) (e4 : List Cidr4) (e6 : Addresses6)
    (g4 : List U32) (g6 : List U128) (redir : Option (U32 × U32 × U8 × U32)) (f : StackBoundary.Frame) :
    OwedFrameOk { c with loopback := b, reassembly_timeout_ms := ms } e4 e6 g4 g6 redir f ↔
      OwedFrameOk c e4 e6 g4 g6 redir f := by
  unfold OwedFrameOk
  simp only [firstHop_setHost, cacheAfterSend_setHost]
  exact Iff.rfl

/-- A reassembly matched to its slot stays matched: `SlotMatches` reads the host only through
`destined4`. -/
theorem slotMatches_setHost (c : Config) (b : Bool) (ms : U64) (e4 : List Cidr4) (e6 : Addresses6)
    (g4 : List U32) (g6 : List U128) {dataMax : Nat} {bs : Slice U8} {i : Nat} {sl : reasm.Slot}
    {k : Key} {q : Reassembly} (h : SlotMatches (hostOf c e4 e6 g4 g6) dataMax bs i sl k q) :
    SlotMatches (hostOf { c with loopback := b, reassembly_timeout_ms := ms } e4 e6 g4 g6)
      dataMax bs i sl k q := by
  refine (SlotMatchesFrame.matches_iff _ _ _ _ _ _ _).2 fun f => ?_
  have hf := (SlotMatchesFrame.matches_iff _ _ _ _ _ _ _).1 h f
  cases f
  all_goals exact hf

/-- The reassembly table's invariant holds under the host with the new setting. -/
theorem reasmInv_setHost (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (b : Bool) (ms : U64) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32)
    (g6 : List U128) {r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {qr : List (Key × Reassembly)}
    (h : ReasmInv mem (hostOf c e4 e6 g4 g6) r qr) :
    ReasmInv mem (hostOf { c with loopback := b, reassembly_timeout_ms := ms } e4 e6 g4 g6) r qr := by
  refine { wf := h.wf, pairwise := h.pairwise, matchSlices := fun ss bs h1 h2 => ?_, turnOrder := h.turnOrder }
  obtain ⟨a, d1, d2⟩ := h.matchSlices ss bs h1 h2
  refine ⟨a, fun i hi hl ha => ?_, fun k q hk => ?_⟩
  · obtain ⟨q, hq, hm⟩ := d1 i hi hl ha
    exact ⟨q, hq, slotMatches_setHost c b ms e4 e6 g4 g6 hm⟩
  · obtain ⟨i, hi⟩ := d2 k q hk
    exact ⟨i,
      { lt_count := hi.lt_count
        lt_len := hi.lt_len
        active := hi.active
        slot_matches := slotMatches_setHost c b ms e4 e6 g4 g6 hi.slot_matches }⟩

/-- Every IPv4 reassembly the reassembly table's invariant matches to a slot may time out
(`IpInv.reasmV4Ok`): an abandoned one silently, a gathering one by `v4_expirable_of_zero` from
the kept headers of its offset-zero fragment. -/
theorem v4Expirable_of_reasmInv (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
    (hok : ConfigOk c e4 e6 g4 g6)
    {r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {qr : List (Key × Reassembly)}
    (h : ReasmInv mem (hostOf c e4 e6 g4 g6) r qr) :
    ∀ k x, (k, x) ∈ qr → (∃ s d p i, k = .v4 s d p i) →
      ∀ redir st, PathsInv c redir st → RedirUsable e4 c redir →
        V4ExpirableWith (hostOf c e4 e6 g4 g6) st (RestFrameOk c e4 e6 g4 g6 redir) x := by
  intro k x hk hv4 redir st hp hru
  obtain ⟨ss, bs, hsl⟩ := h.wf.memSlices
  obtain ⟨-, -, found⟩ := h.matchSlices ss bs hsl.slots_ref hsl.memory_ref
  obtain ⟨i, hi⟩ := found k x hk
  have m := hi.slot_matches
  cases hab : x.abandoned with
  | true => exact Or.inl (Or.inr (Or.inl hab))
  | false =>
    have hph : (ss.val[i]'hi.lt_len).phase = .Gathering := by
      rcases m.phaseMatch with ⟨hg, -⟩ | ⟨-, ha⟩
      · exact hg
      · rw [hab] at ha; cases ha
    have G := m.gathering hph
    have hver : (ss.val[i]'hi.lt_len).key.version = .V4 := by
      obtain ⟨s0, d0, p0, i0, rfl⟩ := hv4
      have hke := m.keyEq
      unfold keyOf at hke
      cases hv : (ss.val[i]'hi.lt_len).key.version
      · rfl
      · rw [hv] at hke; cases hke
    let src : U32 := ⟨BitVec.ofNat 32 (ss.val[i]'hi.lt_len).key.source.val⟩
    let dst : U32 := ⟨BitVec.ofNat 32 (ss.val[i]'hi.lt_len).key.destination.val⟩
    have hsrc : src.val = (ss.val[i]'hi.lt_len).key.source.val % 2 ^ 32 := by
      show (BitVec.ofNat 32 _).toNat = _; simp
    have hdst : dst.val = (ss.val[i]'hi.lt_len).key.destination.val % 2 ^ 32 := by
      show (BitVec.ofNat 32 _).toNat = _; simp
    have hz_inv : ∀ z, x.zero = some z →
        ZeroExpirable4 c e4 e6 g4 g6 src dst (ss.val[i]'hi.lt_len).key.protocol z := by
      intro z hz
      have hzm := G.zero_kept z hz
      rw [hver] at hzm
      obtain ⟨_, _, _, _, h20z, h60z, _, htz, _, htrz, hfoz, hmfz, hhlz, htlz, hsz, hdz, hdestz,
        hprz, _⟩ := hzm
      exact
        { header_take := by rw [hhlz]; exact htz
          trusted := htrz
          fragment_offset_zero := hfoz
          more_fragments := hmfz
          header_ge_20 := by omega
          header_le_60 := by omega
          total_eq_length := htlz
          source_eq := by rw [hsz, hsrc]
          destination_eq := by rw [hdz, hdst]
          destined := hdestz
          protocol_eq := hprz }
    exact v4_expirable_of_zero c e4 e6 g4 g6 hok x src dst _ hz_inv redir st hp hru

end IpLayerSetters
