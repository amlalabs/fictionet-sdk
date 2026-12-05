import Ipv6Upper
import IpLayer.Lemmas.V6.Base.WalkChainEqWalkAux
import IpLayer.Lemmas.V6.Send.HostSameCore
import IpLayer.Lemmas.SpecFields.Ipv6Codec

/-! # A Packet Too Big lowers the PMTU of its path (`v6.too_big`, RFC 8201 4)

* `too_big_spec`: for a Packet Too Big reporting `mtu` whose message quotes `q0`,
  `v6.too_big` changes nothing for a report below 1280 octets or a quote with no
  upper layer, and otherwise sets the entry of `q0`'s path; the change, read as
  `rfc/ip`'s PMTU records, is the one `TooBigReceived6` allows;
* `hostSameCore_pmtu`, `pathsInv_with_pmtu`, `ipInv_with_pmtu`: the invariants hold
  after the entries change with the records. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerV6

variable {M A4 A6 R4 R6 Sl Re Ms Mb : Type}

/-- `HostSameCore` holds with the Path MTU entries put back. -/
theorem hostSameCore_pmtu
    {h1 h2 : Host M A4 A6 R4 R6 Sl Re Ms Mb} (hs : HostSameCore h1 h2) :
    HostSameCore h1 { h2 with pmtu6 := h1.pmtu6 } :=
  { hs with pmtu6 := rfl }

/-- `PathsInv` holds of the records the entries stand for, whatever they are,
while they are within their bounds. -/
theorem pathsInv_with_pmtu {c : Config} {redir : Option (U32 × U32 × U8 × U32)} {st : HostPaths}
    (hp : PathsInv c redir st) {t : List Pmtu6} (ok : IpLayerPmtu.TableOk c.mtu.val t) :
    PathsInv c redir { st with paths := IpLayerPmtu.pmtuPaths t } :=
  ⟨hp.1, IpLayerPmtu.shape_of_table ok, hp.2.2.1, hp.2.2.2⟩

/-- `IpInv0` holds after the IPv6 Path MTU entries become `t` and the PMTU
records become those `t` stands for. -/
theorem ipInv0_with_pmtu
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb} {q : Whole.State}
    (hinv : IpInv0 mem c e4 e6 g4 g6 s q) (t : Std.Array Pmtu6 61#usize)
    (ok : IpLayerPmtu.TableOk c.mtu.val t.val) :
    IpInv0 mem c e4 e6 g4 g6 { s with host := { s.host with pmtu6 := t } }
      { q with paths := { q.paths with paths := IpLayerPmtu.pmtuPaths t.val } } :=
  { memLaws := hinv.memLaws, cfgEq := hinv.cfgEq, cfgOk := hinv.cfgOk,
    pmax := hinv.pmax.frame rfl rfl rfl, addr4 := hinv.addr4, addr6 := hinv.addr6,
    groups4 := hinv.groups4, groups6 := hinv.groups6,
    last4 := hinv.last4, last4Redir := hinv.last4Redir, last6 := hinv.last6,
    reasm := hinv.reasm, reasmV4Ok := hinv.reasmV4Ok, owed := hinv.owed,
    icmpCountHalf := hinv.icmpCountHalf, icmpSize := hinv.icmpSize, owedOk := hinv.owedOk,
    limit := hinv.limit, limit4 := hinv.limit4, limitNow := hinv.limitNow,
    paths := pathsInv_with_pmtu hinv.paths ok, sent4Atomic := hinv.sent4Atomic,
    heldNone := hinv.heldNone, defaults := hinv.defaults,
    frozen := hinv.frozen_of rfl rfl rfl rfl rfl, sound := hinv.sound, v4Live := hinv.v4Live,
    pmtu := ⟨rfl, ok⟩, pmtu4 := hinv.pmtu4, acquiring4 := hinv.acquiring4 }

/-- `IpInv` holds after the IPv6 Path MTU entries become `t` and the PMTU
records become those `t` stands for. -/
theorem ipInv_with_pmtu
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb} {q : Whole.State}
    (hinv : IpInv mem c e4 e6 g4 g6 s q) (t : Std.Array Pmtu6 61#usize)
    (ok : IpLayerPmtu.TableOk c.mtu.val t.val) :
    IpInv mem c e4 e6 g4 g6 { s with host := { s.host with pmtu6 := t } }
      { q with paths := { q.paths with paths := IpLayerPmtu.pmtuPaths t.val } } :=
  { ipInv0_with_pmtu hinv.toIpInv0 t ok with holdNone := hinv.holdNone }

/-- What `v6.too_big` does with a Packet Too Big: the Path MTU entries become `t`. -/
structure TooBigPost
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State) (now : U64) (mtu : U32)
    (d : Slice U8) (at_ end_ : Usize) (q0 : Bytes) (t : Std.Array Pmtu6 61#usize) : Prop where
  too_big_ok : v6.too_big mem s.host now mtu d at_ end_ = ok { s.host with pmtu6 := t }
  table_ok : IpLayerPmtu.TableOk c.mtu.val t.val
  /-- A report below 1280 octets, or a quote with no upper layer, changes nothing. -/
  unchanged : ((mtu.val < 1280 ∨ invokingProtocol q0 = none) → t = s.host.pmtu6)
  /-- Otherwise the PMTU records change as `TooBigReceived6` allows. -/
  received : (1280 ≤ mtu.val → ∀ pr, invokingProtocol q0 = some pr → ∀ sent,
        TooBigReceived6 (q.cfg6 (hostOf c e4 e6 g4 g6)) q.paths now.val (Whole.key6 q0) mtu.val sent
          { q.paths with paths := IpLayerPmtu.pmtuPaths t.val })

/-- `v6.too_big` for a Packet Too Big reporting `mtu` whose message lies in `d`
from `at_` to `end_`, quoting `q0` (the octets from `at_ + 8`): the Path MTU
entries become `t`, within their bounds; nothing changes for a report below
1280 octets (RFC 8201 4: "it must discard it") or a quote with no upper layer;
otherwise the PMTU records change as `TooBigReceived6` allows for `q0`'s path
(RFC 8201 4, 5.2). -/
theorem too_big_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State) (hinv : IpInv0 mem c e4 e6 g4 g6 s q)
    (now : U64) (mtu : U32)
    (d : Slice U8) (at_ end_ : Usize) (hat : at_.val ≤ end_.val) (hend : end_.val ≤ d.length)
    (q0 : Bytes) (hq0 : at_.val + 8 ≤ end_.val → wire (d.val.slice (at_.val + 8) end_.val) = q0)
    (hq0len : q0.length = end_.val - at_.val - 8) :
    ∃ t : Std.Array Pmtu6 61#usize,
      TooBigPost mem c e4 e6 g4 g6 s q now mtu d at_ end_ q0 t := by
  obtain ⟨hlo, hhi⟩ := hostOf_mtu4_ge_576 hinv.cfgOk
  -- No change: the entries stay.
  have hkeep : v6.too_big mem s.host now mtu d at_ end_ = ok s.host →
      (mtu.val < 1280 ∨ invokingProtocol q0 = none) →
      ∃ t : Std.Array Pmtu6 61#usize,
        TooBigPost mem c e4 e6 g4 g6 s q now mtu d at_ end_ q0 t := by
    intro htb hwhy
    refine ⟨s.host.pmtu6,
      { too_big_ok := htb
        table_ok := hinv.pmtu.2
        unchanged := fun _ => rfl
        received := fun h1280 pr hpr => ?_ }⟩
    rcases hwhy with hlt | hnone
    · omega
    · rw [hnone] at hpr; cases hpr
  have hmtu_u : (UScalar.cast .Usize mtu : Usize).val = mtu.val := U32.cast_Usize_val_eq mtu
  have h1280_v : v6.MTU_MIN.val = 1280 := by unfold v6.MTU_MIN; rfl
  by_cases hlt1280 : UScalar.cast .Usize mtu < v6.MTU_MIN
  · have hlt_v : mtu.val < 1280 := by
      have h1 : (UScalar.cast .Usize mtu : Usize).val < v6.MTU_MIN.val := by scalar_tac
      omega
    exact hkeep (by
      unfold v6.too_big
      exact v6_step_bind (show lift (UScalar.cast .Usize mtu) = ok _ from rfl) (by rw [v6_if_t hlt1280])) (Or.inl hlt_v)
  have hge_v : 1280 ≤ mtu.val := by
    have h1 : v6.MTU_MIN.val ≤ (UScalar.cast .Usize mtu : Usize).val := by scalar_tac
    omega
  obtain ⟨diff, hdiff_ok, hdiff_v⟩ := ok_of_spec (UScalar.sub_spec (x := end_) (y := at_) hat)
  have hdiff_val : diff.val = end_.val - at_.val := hdiff_v.1
  by_cases hshort : diff < 8#usize
  · have hq0_nil : q0.length < 40 := by
      have : diff.val < 8 := hshort
      omega
    have hnone : invokingProtocol q0 = none := by
      unfold invokingProtocol; rw [v6_if_t (Or.inl hq0_nil)]
    exact hkeep (by
      unfold v6.too_big
      exact v6_step_bind (show lift (UScalar.cast .Usize mtu) = ok _ from rfl) (by
        rw [v6_if_f hlt1280]; exact v6_step_bind hdiff_ok (by rw [v6_if_t hshort])))
      (Or.inr hnone)
  have hle8 : at_.val + 8 ≤ end_.val := by
    have : ¬ diff.val < 8 := hshort
    omega
  have hadd8 : at_.val + 8 ≤ Usize.max := Nat.le_trans hle8 (by scalar_tac)
  obtain ⟨at8, hat8, hat8v⟩ := ok_of_spec (Usize.add_spec (x := at_) (y := 8#usize) hadd8)
  have hat8_val : at8.val = at_.val + 8 := hat8v
  obtain ⟨qsl, hqsl_ok, hqsl_v, _⟩ :=
    ok_of_spec (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec { start := at8, «end» := end_ } d
      (by change at8.val ≤ end_.val; omega) hend)
  dsimp only at hqsl_v
  have hqsl_w : wire qsl.val = q0 := by rw [hqsl_v, hat8_val]; exact hq0 hle8
  have hqsl_w' : List.map (fun x : U8 => ({ toBitVec := x.bv } : UInt8)) qsl.val = q0 := hqsl_w
  obtain ⟨ofix, hfix_ok, hfix_spec⟩ := ok_of_spec (Ipv6Write.ipv6_fixed_read Ipv6Walk.C qsl)
  rw [hqsl_w'] at hfix_spec
  cases ofix with
  | none =>
    have hbad : q0.length < 40 ∨ v6Version q0 ≠ 6 := by
      rcases hfix_spec with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact Or.inl h1
      · exact Or.inr h2.2
    have hnone : invokingProtocol q0 = none := by
      unfold invokingProtocol; rw [v6_if_t hbad]
    exact hkeep (by
      unfold v6.too_big
      exact v6_step_bind (show lift (UScalar.cast .Usize mtu) = ok _ from rfl) (by
        rw [v6_if_f hlt1280]; exact v6_step_bind hdiff_ok (by
          rw [v6_if_f hshort]; exact v6_step_bind hat8 (v6_step_bind hqsl_ok (v6_step_bind hfix_ok rfl))))) (Or.inr hnone)
  | some orig =>
    have hfx := Ipv6FixedFields.of (f := orig) hfix_spec
    have hq40 := hfx.len_ge_40; have hqv6 := hfx.version_6; have hqnh := hfx.next_header_eq
    have hqdst := hfx.destination_eq
    have h40_hdr : v6.HEADER = 40#usize := by unfold v6.HEADER fictionet_proto_ip.ipv6.HEADER; rfl
    have hqlen_eq : qsl.length = q0.length := by rw [← hqsl_w, wire_length]
    obtain ⟨ou, hou_ok, hou_eq⟩ :=
      ok_of_spec (Ipv6Upper.ipv6_upper qsl orig.next_header v6.HEADER (qsl.length + 1) (by omega))
    have hqu_eq : quotedUpper (qsl.length + 1) (List.map (fun x : U8 => ({ toBitVec := x.bv } : UInt8)) qsl.val)
        orig.next_header.val v6.HEADER.val = chainUpperAt (v6NextHeader q0) 40 (q0.drop 40) := by
      rw [hqsl_w', h40_hdr, show (40#usize : Usize).val = 40 from rfl, hqnh]
      exact quotedUpper_eq_chainUpperAt q0 (qsl.length + 1) (v6NextHeader q0) 40 (by omega) hq40
    rw [hqu_eq] at hou_eq
    have hshift : chainUpperAt (v6NextHeader q0) 40 (q0.drop 40) =
        (chainUpperAt (v6NextHeader q0) 0 (q0.drop 40)).map (fun p => (p.1, p.2 + 40)) := by
      simpa using chainUpperAt_shift (v6NextHeader q0) 0 40 (q0.drop 40)
    cases ou with
    | none =>
      have hcu0 : chainUpperAt (v6NextHeader q0) 0 (q0.drop 40) = none := by
        rw [hshift] at hou_eq
        cases h0 : chainUpperAt (v6NextHeader q0) 0 (q0.drop 40) with
        | none => rfl
        | some _ => rw [h0] at hou_eq; simp at hou_eq
      have hnone : invokingProtocol q0 = none := by
        unfold invokingProtocol
        rw [v6_if_f (by push Not; exact ⟨hq40, hqv6⟩), chainUpper_of_chainUpperAt (q0.drop 40) (v6NextHeader q0) 0,
          hcu0]
        rfl
      exact hkeep (by
        unfold v6.too_big
        exact v6_step_bind (show lift (UScalar.cast .Usize mtu) = ok _ from rfl) (by
          rw [v6_if_f hlt1280]; exact v6_step_bind hdiff_ok (by
            rw [v6_if_f hshort]; exact v6_step_bind hat8 (v6_step_bind hqsl_ok (v6_step_bind hfix_ok (v6_step_bind hou_ok rfl)))))) (Or.inr hnone)
    | some pr_up =>
      have hcfg := hinv.cfgEq
      obtain ⟨t, a, htooBigPost⟩ := IpLayerPmtu.too_big6_spec mem s.host now orig.destination mtu
        (by rw [hcfg]; omega)
      have htb := htooBigPost.run; have htv := htooBigPost.table_eq
      have hav := htooBigPost.estimate
      have ht : s.host.pmtu6.val.length = 61 := by simp
      have hslot : IpLayerPmtu.slotOf (Whole.key6 q0).destination = orig.destination.val % 61 := by
        show IpLayerPmtu.slotOf (destination6 q0) = _
        rw [destination6_eq q0 hq40, ← hqdst]
        exact IpLayerPmtu.slotOf_natBytes _ (by have := orig.destination.hmax; simpa using this)
      let cfg := q.cfg6 (hostOf c e4 e6 g4 g6)
      have hpmax := hinv.pmax.frame rfl rfl rfl
      have native := hpmax.mtu6_eq; have floor := hpmax.mtu6_floor; have bounded := hpmax.mtu6_le
      have positive : 0 < cfg.mtu6 := by
        change min c.mtu.val 1280 ≤ cfg.mtu6 at floor
        omega
      have hrec := fun sent => IpLayerPmtu.too_big6_received_effective cfg rfl rfl
        floor bounded positive ht hinv.pmtu.1 hinv.pmtu.2 (k := Whole.key6 q0) rfl now mtu
        hge_v a (by simp only [hslot, hav, cfg, native, IpLayerPmtu.hostMtu6]) sent
      refine ⟨t,
        { too_big_ok := (by
            unfold v6.too_big
            exact v6_step_bind (show lift (UScalar.cast .Usize mtu) = ok _ from rfl) (by
              rw [v6_if_f hlt1280]; exact v6_step_bind hdiff_ok (by
                rw [v6_if_f hshort]; exact v6_step_bind hat8 (v6_step_bind hqsl_ok (v6_step_bind hfix_ok (v6_step_bind hou_ok htb))))))
          table_ok := by rw [htv, ← hslot]; exact (hrec true).2
          unchanged := ?_
          received := fun _ _ _ sent => by rw [htv, ← hslot]; exact (hrec sent).1 }⟩
      rintro (hlt | hnone)
      · omega
      · exfalso
        rcases pr_up with ⟨pr_u, up_u⟩
        have hcu40 : chainUpperAt (v6NextHeader q0) 40 (q0.drop 40) = some (pr_u.val, up_u.val) := hou_eq.symm
        rw [hshift] at hcu40
        unfold invokingProtocol at hnone
        rw [v6_if_f (by push Not; exact ⟨hq40, hqv6⟩), chainUpper_of_chainUpperAt (q0.drop 40) (v6NextHeader q0) 0]
          at hnone
        cases h0 : chainUpperAt (v6NextHeader q0) 0 (q0.drop 40) with
        | none => rw [h0] at hcu40; simp at hcu40
        | some _ => rw [h0] at hnone; simp at hnone

end IpLayerV6
