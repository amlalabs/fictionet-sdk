import Ipv6Walk.Walk
import Ipv6Walk.WholePacket
import Ipv6Walk.Constants

open Aeneas Aeneas.Std Result
open fictionet_proto_ip FictionetSpec.Ip

set_option autoImplicit false

namespace Ipv6Walk

/-- The octets of translated bytes, as the spec reads them. -/
local notation "wire" l => List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) l


variable {R : Type} {inst : ipv6.Recognizes R} {cfg : Ipv6Config} (hrep : Represents inst cfg)
-- `ipv6::decode` hands every upper-layer protocol to its caller, so the node it
-- is read against recognizes them all (`R::upper` is the sender's, `ipv6::encode`'s).
variable (hup : ∀ n, cfg.recognizesUpper n = true)


/-- The options check's answer against both `walkOptions`'s stop `w` and
`optionLimitStop`'s first limit violation `lim`. -/
def OptRel (r : core.result.Result Unit ipv6.Error) (w : Option Ipv6Error) (lim : Option Nat) : Prop :=
  match r with
  | .Ok _ => w = none ∧ lim = none
  | .Err (.OptionLimit q) => lim = some q.val ∧ optionErrorBefore q.val w = false
  | .Err e => w = spec6 e ∧
      match lim with
      | none => True
      | some rejected => optionErrorBefore rejected w = true


/-- The spec's tail for a Rust tail: a fragment's data starts after its
header. -/
def tailSpec : ipv6.Tail → Ipv6Tail
  | .Upper pr a => .upper pr.val a.val
  | .Ipsec pr a => .ipsec pr.val a.val
  | .NoNext a => .noNext a.val
  | .Fragment a => .fragmentData (a.val + 8)


/-- A Rust step against the spec walk `cw` and option-limit walk `lim` from `pos`. -/
def StepRel (cfg : Ipv6Config) (p : Slice U8) (bd : ipv6.Bounds) (cw : ChainWalk) (lim : Option Nat) (pos : Nat) : ipv6.Step → Prop
  | .Next n a f => pos < a.val ∧ a.val ≤ bd.end.val ∧
      (WC cfg p bd n.val f.val false a.val).result = cw.result ∧
      (∀ e ∈ (WC cfg p bd n.val f.val false a.val).soft, e ∈ cw.soft) ∧
      WL cfg p bd n.val f.val false a.val = lim
  | .End t => cw.result = .ok (tailSpec t) ∧ lim = none
  | .Refused (.OptionLimit q) => lim = some q.val
  | .Refused e => (match spec6 e with | some err => Refuses cw err | none => False) ∧ lim = none


private theorem OptRel_eq : OptRel = Ipv6WalkInternal.OptRel := by
  funext r w lim
  cases r with
  | Ok _ => rfl
  | Err e => cases e <;> cases lim <;> simp [OptRel, Ipv6WalkInternal.OptRel]

private theorem tailSpec_eq : tailSpec = Ipv6WalkInternal.tailSpec := by
  funext t; cases t <;> rfl

private theorem StepRel_eq : StepRel = Ipv6WalkInternal.StepRel := by
  funext cfg p bd cw lim pos s
  cases s with
  | Next _ _ _ => rfl
  | End t => simp [StepRel, Ipv6WalkInternal.StepRel, tailSpec_eq]
  | Refused e => cases e <;> simp [StepRel, Ipv6WalkInternal.StepRel, spec6]

include hrep in
/-- The options of a Hop-by-Hop (`hbh`) or Destination Options header, from
`start` to `stop`: refused where `walkOptions` or `optionLimitStop` stops. -/
theorem options_spec (p : Slice U8) (start stop base : Usize) (carrier : ipv6.Carrier) (hbh : Bool)
    (is : hbh = true ↔ carrier = .HopByHop) (hs : Nat) (inside : stop.val ≤ p.length)
    (ordered : start.val ≤ stop.val) :
    ipv6.options inst p start stop carrier base ⦃ r =>
      OptRel r
        (walkOptions cfg hbh hs base.val start.val (seg (wire p.val) start.val stop.val)).stop
        (optionLimitStop 8 start.val 0 0 (seg (wire p.val) start.val stop.val)) ⦄ := by
  rw [OptRel_eq]
  exact Ipv6WalkInternal.options_spec hrep p start stop base carrier hbh is.symm hs inside ordered

include hrep in
theorem ext_spec (p : Slice U8) (bd : ipv6.Bounds) (next : U8) (at' field : Usize) (first : Bool)
    (hE : bd.end.val ≤ p.length) (hpos : at'.val ≤ bd.end.val)
    (hx : next.val = 0 ∨ next.val = 60 ∨ next.val = 43) (hf : next.val = 0 → first = true) :
    ipv6.extension inst p bd next at' field ⦃ s =>
      StepRel cfg p bd (WC cfg p bd next.val field.val first at'.val)
        (WL cfg p bd next.val field.val first at'.val) at'.val s ⦄ := by
  rw [StepRel_eq]
  exact Ipv6WalkInternal.ext_spec hrep p bd next at' field first hE hpos hx hf

include hrep in
theorem frag_spec (p : Slice U8) (bd : ipv6.Bounds) (at' : Usize) (nhPos : Nat) (first : Bool)
    (hE : bd.end.val ≤ p.length) (h40 : 40 ≤ at'.val) (hpos : at'.val ≤ bd.end.val)
    (hend : bd.end.val = 40 + bd.payload.val) :
    ipv6.fragment inst p bd at' ⦃ s =>
      StepRel cfg p bd (WC cfg p bd nhFragment nhPos first at'.val)
        (WL cfg p bd nhFragment nhPos first at'.val) at'.val s ⦄ := by
  rw [StepRel_eq]
  exact Ipv6WalkInternal.frag_spec hrep p bd at' nhPos first hE h40 hpos hend

include hup in
theorem ah_spec (p : Slice U8) (bd : ipv6.Bounds) (at' field : Usize) (first : Bool)
    (hE : bd.end.val ≤ p.length) (hpos : at'.val ≤ bd.end.val) :
    ipv6.ah p bd.end at' field ⦃ s =>
      StepRel cfg p bd (WC cfg p bd nhAuth field.val first at'.val)
        (WL cfg p bd nhAuth field.val first at'.val) at'.val s ⦄ := by
  rw [StepRel_eq]
  exact Ipv6WalkInternal.ah_spec hup p bd at' field first hE hpos

include hup in
theorem esp_spec (p : Slice U8) (bd : ipv6.Bounds) (at' field : Usize) (first : Bool)
    (hE : bd.end.val ≤ p.length) (hpos : at'.val ≤ bd.end.val) :
    ipv6.esp p bd.end at' field ⦃ s =>
      StepRel cfg p bd (WC cfg p bd 50 field.val first at'.val)
        (WL cfg p bd 50 field.val first at'.val) at'.val s ⦄ := by
  rw [StepRel_eq]
  exact Ipv6WalkInternal.esp_spec hup p bd at' field first hE hpos

include hrep hup in
theorem step_spec (p : Slice U8) (bd : ipv6.Bounds) (next : U8) (at' field : Usize) (first : Bool)
    (hE : bd.end.val ≤ p.length) (h40 : 40 ≤ at'.val) (hpos : at'.val ≤ bd.end.val)
    (hend : bd.end.val = 40 + bd.payload.val) :
    ipv6.step inst p bd next at' field first ⦃ s =>
      StepRel cfg p bd (WC cfg p bd next.val field.val first at'.val)
        (WL cfg p bd next.val field.val first at'.val) at'.val s ⦄ := by
  rw [StepRel_eq]
  exact Ipv6WalkInternal.step_spec hrep hup p bd next at' field first hE h40 hpos hend

include hrep hup in
theorem loop_spec (p : Slice U8) (bd : ipv6.Bounds) (hE : bd.end.val ≤ p.length)
    (hend : bd.end.val = 40 + bd.payload.val) :
    ∀ n (going : ipv6.Step) (nh nhPos : Nat) (first : Bool) (pos : Nat) (nx : U8) (a f : Usize) (fst : Bool),
      bd.end.val - pos ≤ n → 40 ≤ pos → pos ≤ bd.end.val →
      StepRel cfg p bd (WC cfg p bd nh nhPos first pos) (WL cfg p bd nh nhPos first pos) pos going →
      ipv6.walk_loop inst going p bd nx a f fst ⦃ r => match r.2 with
        | .Next _ _ _ => False
        | .End t => (WC cfg p bd nh nhPos first pos).result = .ok (tailSpec t) ∧
            WL cfg p bd nh nhPos first pos = none
        | .Refused (.OptionLimit q) => WL cfg p bd nh nhPos first pos = some q.val
        | .Refused e =>
            (match spec6 e with | some err => Refuses (WC cfg p bd nh nhPos first pos) err | none => False) ∧
            WL cfg p bd nh nhPos first pos = none ⦄ := by
  rw [StepRel_eq, tailSpec_eq]
  exact Ipv6WalkInternal.loop_spec hrep hup p bd hE hend

include hrep hup in
theorem walk_spec (p : Slice U8) (bd : ipv6.Bounds) (hE : bd.end.val ≤ p.length) (h40 : 40 ≤ bd.end.val)
    (hend : bd.end.val = 40 + bd.payload.val) :
    ipv6.walk inst p bd ⦃ r => match r with
      | .Ok (t, _) => (WC cfg p bd (byteAt (wire p.val) 6) 6 true 40).result = .ok (tailSpec t) ∧
          WL cfg p bd (byteAt (wire p.val) 6) 6 true 40 = none
      | .Err (.OptionLimit q) => WL cfg p bd (byteAt (wire p.val) 6) 6 true 40 = some q.val
      | .Err e =>
          (match spec6 e with | some err => Refuses (WC cfg p bd (byteAt (wire p.val) 6) 6 true 40) err | none => False) ∧
          WL cfg p bd (byteAt (wire p.val) 6) 6 true 40 = none ⦄ := by
  apply WP.spec_mono (Ipv6WalkInternal.walk_spec hrep hup p bd hE h40 hend)
  intro r hr
  cases r with
  | Ok tf => simpa [tailSpec_eq] using hr
  | Err e => exact hr

include hrep in
theorem missing_jumbo_spec (p : Slice U8) (h40 : 40 ≤ p.length)
    (hpl0 : v6PayloadLength (wire p.val) = 0) (hnh : v6NextHeader (wire p.val) = 0)
    (hv : v6ValidJumboField (wire p.val) = none) :
    ipv6.missing_jumbo inst p ⦃ e =>
      match e with
      | .OptionLimit q =>
        48 + 8 * byteAt (wire p.val) 41 ≤ (wire p.val).length ∧
        let area := slice (wire p.val) 42 (6 + 8 * byteAt (wire p.val) 41)
        optionLimitStop 8 42 0 0 area = some q.val ∧
        optionErrorBefore q.val (walkOptions cfg true 40 0 42 area).stop = false
      | _ => (match spec6 e with | some err => Refuses (ipv6Walk cfg (wire p.val)) err | none => False) ∧
        (48 + 8 * byteAt (wire p.val) 41 ≤ (wire p.val).length →
          let area := slice (wire p.val) 42 (6 + 8 * byteAt (wire p.val) 41)
          match optionLimitStop 8 42 0 0 area with
          | none => True
          | some rej => optionErrorBefore rej (walkOptions cfg true 40 0 42 area).stop = true) ⦄ := by
  exact Ipv6WalkInternal.missing_jumbo_spec hrep p h40 hpl0 hnh hv

/-- What a packet `ipv6::decode` accepts shows about its walk: the bounds it walked in, no Jumbo Payload option
missing, the walk itself, and `WalkShows` for the tail and the field it returns. -/
structure DecodeShows (inst : ipv6.Recognizes R) (cfg : Ipv6Config) (p : Slice U8) (k : ipv6.Packet) : Prop where
  no_missing_jumbo : ¬ (v6PayloadLength (wire p.val) = 0 ∧ v6NextHeader (wire p.val) = nhHopByHop ∧
      v6ValidJumboField (wire p.val) = none)
  bounds : ∃ bd : ipv6.Bounds, bd.end = k.end ∧ bd.end.val ≤ p.length ∧ bd.end.val = 40 + bd.payload.val ∧
      bd.payload.val = v6PacketPayloadLength (wire p.val) ∧ bd.base.val = v6PayloadLength (wire p.val) ∧
      ipv6.walk inst p bd = ok (.Ok (k.tail, k.field)) ∧ WalkShows cfg p bd k.tail k.field

/-- What a packet `ipv6::decode` refuses for a malformed AH or ESP shows about its walk: the bounds it walked in,
no Jumbo Payload option missing, and `MalformedShows` for the field that names the header. -/
structure DecodeMalformed (cfg : Ipv6Config) (p : Slice U8) (field : Usize) : Prop where
  no_missing_jumbo : ¬ (v6PayloadLength (wire p.val) = 0 ∧ v6NextHeader (wire p.val) = nhHopByHop ∧
      v6ValidJumboField (wire p.val) = none)
  bounds : ∃ bd : ipv6.Bounds, bd.end.val ≤ p.length ∧ bd.end.val = 40 + bd.payload.val ∧
      bd.payload.val = v6PacketPayloadLength (wire p.val) ∧ bd.base.val = v6PayloadLength (wire p.val) ∧
      MalformedShows cfg p bd field

/-- The spec's walk of the whole packet is its walk in the bounds of the packet. -/
theorem walk_in_bounds {p : Slice U8} {bd : ipv6.Bounds} (hend : bd.end.val = 40 + bd.payload.val)
    (hpay : bd.payload.val = v6PacketPayloadLength (wire p.val)) (hbase : bd.base.val = v6PayloadLength (wire p.val))
    (hnot : ¬ (v6PayloadLength (wire p.val) = 0 ∧ v6NextHeader (wire p.val) = nhHopByHop ∧
      v6ValidJumboField (wire p.val) = none)) :
    WC cfg p bd (byteAt (wire p.val) 6) 6 true 40 = ipv6Walk cfg (wire p.val) := by
  rw [walk_eq _ hnot]
  unfold WC v6Payload
  simp only [hpay, hend, hbase, slice_seg]
  congr

/-- The spec's option-limit walk of the whole packet is its limit walk in the
bounds of the packet. -/
theorem limit_in_bounds {p : Slice U8} {bd : ipv6.Bounds}
    (h40 : 40 ≤ (wire p.val).length) (hfit : 40 + v6PacketPayloadLength (wire p.val) ≤ (wire p.val).length)
    (v6 : v6Version (wire p.val) = 6)
    (hearly : v6EarlyHbhError cfg (wire p.val) = none)
    (hearly_lim : v6EarlyHbhLimit cfg 8 (wire p.val) = none)
    (hend : bd.end.val = 40 + bd.payload.val)
    (hpay : bd.payload.val = v6PacketPayloadLength (wire p.val)) (hbase : bd.base.val = v6PayloadLength (wire p.val))
    (hnot : ¬ (v6PayloadLength (wire p.val) = 0 ∧ v6NextHeader (wire p.val) = nhHopByHop ∧
      v6ValidJumboField (wire p.val) = none)) :
    WL cfg p bd (byteAt (wire p.val) 6) 6 true 40 = ipv6OptionLimitAt cfg 8 (wire p.val) := by
  unfold ipv6OptionLimitAt
  simp only [show ¬ ((wire p.val).length < 40 ∨ v6Version (wire p.val) ≠ 6) by omega,
    ↓reduceIte, hearly_lim, hearly, ne_eq, not_true_eq_false, false_or,
    show ¬ (wire p.val).length < 40 + v6PacketPayloadLength (wire p.val) by omega, hnot]
  unfold WL v6Payload
  simp only [hpay, hend, hbase, slice_seg]
  congr

include hrep hup in
/-- The tail of `ipv6.decode` after early Hop-by-Hop option checking passed. -/
theorem decode_tail_spec (p : Slice U8) (base : Usize) (nh : U8)
    (h40' : 40 ≤ p.length) (v6 : v6Version (wire p.val) = 6)
    (bv : base.val = v6PayloadLength (wire p.val))
    (nv : nh.val = v6NextHeader (wire p.val))
    (hearly : v6EarlyHbhError cfg (wire p.val) = none)
    (hearly_lim : v6EarlyHbhLimit cfg 8 (wire p.val) = none) :
    ((do
      let payload ← ipv6.payload_length p base
      let i13 := Slice.len p
      let i14 ← i13 - ipv6.HEADER
      if i14 < payload
      then ok (core.result.Result.Err ipv6.Error.Truncated)
      else
        if ((base = 0#usize) && (nh = ipv6.HOP_BY_HOP)) && (payload <= ipv6.PAYLOAD_MAX)
        then let e ← ipv6.missing_jumbo inst p
             ok (core.result.Result.Err e)
        else
          let i15 ← ipv6.HEADER + payload
          let r1 ← ipv6.walk inst p { «end» := i15, payload, base }
          match r1 with
          | core.result.Result.Ok p1 =>
            let (tail, field) := p1
            let i16 ← ipv6.be128 p 8#usize
            let i17 ← ipv6.be128 p 24#usize
            ok (core.result.Result.Ok
              ({ «end» := i15, tail, field, source := i16, destination := i17 } : ipv6.Packet))
          | core.result.Result.Err error => ok (core.result.Result.Err error)) :
      Result (core.result.Result ipv6.Packet ipv6.Error))
    ⦃ r => match r with
      | .Ok k => (ipv6Walk cfg (wire p.val)).result = .ok (tailSpec k.tail) ∧
          40 ≤ (wire p.val).length ∧ 40 + v6PacketPayloadLength (wire p.val) ≤ (wire p.val).length ∧
          v6Version (wire p.val) = 6 ∧ k.end.val = 40 + v6PacketPayloadLength (wire p.val) ∧
          k.source.val = v6Src (wire p.val) ∧ k.destination.val = v6Dst (wire p.val) ∧
          v6EarlyHbhError cfg (wire p.val) = none ∧
          ipv6OptionLimitAt cfg 8 (wire p.val) = none ∧ DecodeShows inst cfg p k
      | .Err (.OptionLimit q) => ipv6OptionLimitAt cfg 8 (wire p.val) = some q.val
      | .Err e =>
          (match spec6 e with | some err => Ipv6HasError cfg (wire p.val) err | none => False) ∧
          ipv6OptionLimitAt cfg 8 (wire p.val) = none ∧
          ∀ at_ field, e = .IpsecMalformed at_ field → DecodeMalformed cfg p field ⦄ := by
  have hb : (wire p.val).length = p.length := by simp [Slice.length]
  rw [ProtoIp.ipv6_HEADER_eq, ProtoIp.ipv6_HOP_BY_HOP_eq, ProtoIp.ipv6_PAYLOAD_MAX_eq]
  step with payload_length_spec p base h40' bv as ⟨payload, hpay⟩
  step as ⟨i14, hi14⟩
  split
  · rename_i ht
    have hshort : (wire p.val).length < 40 + v6PacketPayloadLength (wire p.val) := by
      rw [hb, ← hpay]; scalar_tac
    simp only [WP.spec_ok, spec6, Ipv6HasError]
    refine ⟨Or.inr ⟨v6, hearly, hshort⟩, ?_, nofun⟩
    unfold ipv6OptionLimitAt
    simp only [show ¬ ((wire p.val).length < 40 ∨ v6Version (wire p.val) ≠ 6) by omega,
      ↓reduceIte, hearly_lim, hshort, or_true]
  rename_i ht
  have hfit : 40 + v6PacketPayloadLength (wire p.val) ≤ (wire p.val).length := by
    rw [hb, ← hpay]; scalar_tac
  split
  · rename_i hj
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hj
    obtain ⟨⟨hb0, h6⟩, hp⟩ := hj
    have pl0 : v6PayloadLength (wire p.val) = 0 := by rw [← bv, hb0]; rfl
    have nh0 : v6NextHeader (wire p.val) = 0 := by rw [← nv, h6]; rfl
    have hvj : v6ValidJumboField (wire p.val) = none := by
      rw [valid_none_iff _ pl0, ← hpay]; scalar_tac
    apply WP.spec_bind (missing_jumbo_spec hrep p h40' pl0 nh0 hvj)
    intro e he
    cases e with
    | OptionLimit q =>
      obtain ⟨h48, hlim, hbef⟩ := he
      simp only [WP.spec_ok]
      unfold ipv6OptionLimitAt
      simp only [show ¬ ((wire p.val).length < 40 ∨ v6Version (wire p.val) ≠ 6) by omega,
        ↓reduceIte, hearly_lim, hearly, ne_eq, not_true_eq_false, false_or,
        show ¬ (wire p.val).length < 40 + v6PacketPayloadLength (wire p.val) by omega,
        pl0, nh0, nhHopByHop, hvj, and_self,
        show ¬ ((wire p.val).length < 42 ∨ (wire p.val).length < 48 + 8 * byteAt (wire p.val) 41) by omega,
        hlim, hbef, Bool.false_eq_true]
    | Truncated | BadVersion | ExtOverrun _ | FragmentCut _ | OptionOverrun _
    | OptionUnrecognized _ _ | HopByHopMisplaced _ | RoutingUnrecognized _
    | FragmentMisaligned | FragmentTooLong _ | FirstFragmentIncomplete
    | IpsecMalformed _ _ | JumboMalformed _ =>
      simp only [spec6] at he
      obtain ⟨href, hlim⟩ := he
      simp only [WP.spec_ok, spec6]
      refine ⟨hasError_of_refuses _ _ (by rw [hb]; exact h40') hfit v6 href, ?_,
        fun _ _ h => by
          first
          | cases h; done
          | cases h; exact (missing_jumbo_ne_ipsec cfg _ pl0 nh0 hvj _ href).elim⟩
      unfold ipv6OptionLimitAt
      simp only [show ¬ ((wire p.val).length < 40 ∨ v6Version (wire p.val) ≠ 6) by omega,
        ↓reduceIte, hearly_lim, hearly, ne_eq, not_true_eq_false, false_or,
        show ¬ (wire p.val).length < 40 + v6PacketPayloadLength (wire p.val) by omega,
        pl0, nh0, nhHopByHop, hvj, and_self]
      split
      · rfl
      · rename_i hge
        have h48 : 48 + 8 * byteAt (wire p.val) 41 ≤ (wire p.val).length := by omega
        have hlim' := hlim h48
        cases hls : optionLimitStop 8 42 0 0 (slice (wire p.val) 42 (6 + 8 * byteAt (wire p.val) 41)) with
        | none => rfl
        | some rej => rw [hls] at hlim'; simp [hlim']
  rename_i hj
  have hnot : ¬ (v6PayloadLength (wire p.val) = 0 ∧ v6NextHeader (wire p.val) = nhHopByHop ∧
      v6ValidJumboField (wire p.val) = none) := by
    intro ⟨a, c, d⟩
    apply hj
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨UScalar.eq_of_val_eq (by rw [bv, a]; rfl), UScalar.eq_of_val_eq (by rw [nv, c]; rfl)⟩, ?_⟩
    have := (valid_none_iff _ a).mp d
    rw [← hpay] at this; scalar_tac
  step as ⟨i7, hi7⟩
  have inside : i7.val ≤ p.length := by rw [hi7]; scalar_tac
  have weq := walk_in_bounds (cfg := cfg) (p := p) (bd := { «end» := i7, payload := payload, base := base }) hi7 hpay bv hnot
  have leq := limit_in_bounds (cfg := cfg) (p := p) (bd := { «end» := i7, payload := payload, base := base })
    (by rw [hb]; exact h40') hfit v6 hearly hearly_lim hi7 hpay bv hnot
  obtain ⟨r, run, hr⟩ := ok_of_spec (walk_spec hrep hup p { «end» := i7, payload := payload, base := base }
    inside (by rw [hi7]; omega) hi7)
  rw [run, bind_ok]
  rw [weq, leq] at hr
  cases r with
  | Ok tf =>
    obtain ⟨t, fld⟩ := tf
    simp only at hr
    step with be128_spec p 8#usize (by simp only [show (8#usize : Usize).val = 8 from rfl]; omega) as ⟨s8, hs8⟩
    step with be128_spec p 24#usize (by simp only [show (24#usize : Usize).val = 24 from rfl]; omega) as ⟨d24, hd24⟩
    exact ⟨hr.1, by omega, hfit, v6, by rw [hi7, hpay], hs8, hd24, hearly, hr.2, hnot, _, rfl, inside, hi7, hpay, bv, run,
      walk_shows hrep p _ inside (by rw [hi7]; omega) run⟩
  | Err e =>
    cases e with
    | OptionLimit q =>
      simp only [WP.spec_ok]
      exact hr
    | Truncated | BadVersion | ExtOverrun _ | FragmentCut _ | OptionOverrun _
    | OptionUnrecognized _ _ | HopByHopMisplaced _ | RoutingUnrecognized _
    | FragmentMisaligned | FragmentTooLong _ | FirstFragmentIncomplete
    | IpsecMalformed _ _ | JumboMalformed _ =>
      simp only [spec6] at hr
      obtain ⟨href, hlim⟩ := hr
      simp only [WP.spec_ok, spec6]
      exact ⟨hasError_of_refuses _ _ (by rw [hb]; exact h40') hfit v6 href, hlim, fun _ _ h => by
        first
        | cases h; done
        | cases h
          exact ⟨hnot, _, inside, hi7, hpay, bv, walk_malformed_shows hrep p _ inside (by rw [hi7]; omega) run⟩⟩

include hrep hup in
private theorem decode_all (p : Slice U8) :
    ipv6.decode inst p ⦃ r => match r with
      | .Ok k => (ipv6Walk cfg (wire p.val)).result = .ok (tailSpec k.tail) ∧
          40 ≤ (wire p.val).length ∧ 40 + v6PacketPayloadLength (wire p.val) ≤ (wire p.val).length ∧
          v6Version (wire p.val) = 6 ∧ k.end.val = 40 + v6PacketPayloadLength (wire p.val) ∧
          k.source.val = v6Src (wire p.val) ∧ k.destination.val = v6Dst (wire p.val) ∧
          v6EarlyHbhError cfg (wire p.val) = none ∧
          ipv6OptionLimitAt cfg 8 (wire p.val) = none ∧ DecodeShows inst cfg p k
      | .Err (.OptionLimit q) => ipv6OptionLimitAt cfg 8 (wire p.val) = some q.val
      | .Err e =>
          (match spec6 e with | some err => Ipv6HasError cfg (wire p.val) err | none => False) ∧
          ipv6OptionLimitAt cfg 8 (wire p.val) = none ∧
          ∀ at_ field, e = .IpsecMalformed at_ field → DecodeMalformed cfg p field ⦄ := by
  have hb : (wire p.val).length = p.length := by simp [Slice.length]
  unfold ipv6.decode
  simp only []
  split
  · rename_i h
    rw [ProtoIp.ipv6_HEADER_eq] at h
    have hlt : (wire p.val).length < 40 := by rw [hb]; scalar_tac
    simp only [WP.spec_ok, spec6, Ipv6HasError]
    exact ⟨Or.inl hlt, by unfold ipv6OptionLimitAt; split; rfl; rename_i hn; exact (hn (Or.inl hlt)).elim, nofun⟩
  rename_i h40
  rw [ProtoIp.ipv6_HEADER_eq] at h40
  have h40' : 40 ≤ p.length := by scalar_tac
  step with idx_spec p 0#usize (by simp only [show (0#usize : Usize).val = 0 from rfl]; omega) as ⟨i1, hi1⟩
  step as ⟨i2, hi2, _⟩
  have vv : i2.val = v6Version (wire p.val) := by
    rw [hi2, Nat.shiftRight_eq_div_pow, hi1]; rfl
  split
  · rename_i hv
    have hne6 : v6Version (wire p.val) ≠ 6 := by rw [← vv]; simpa using hv
    simp only [WP.spec_ok, spec6, Ipv6HasError]
    exact ⟨⟨by rw [hb]; omega, hne6⟩, by unfold ipv6OptionLimitAt; split; rfl; rename_i hn; exact (hn (Or.inr hne6)).elim, nofun⟩
  rename_i hv
  have v6 : v6Version (wire p.val) = 6 := by rw [← vv]; simpa using hv
  step with be16_spec p 4#usize (by scalar_tac) as ⟨i3, hi3⟩
  step as ⟨base, hbase⟩
  have bv : base.val = v6PayloadLength (wire p.val) := by
    rw [hbase, U16.cast_Usize_val_eq, hi3]; rfl
  step with idx_spec p 6#usize (by simp only [show (6#usize : Usize).val = 6 from rfl]; omega) as ⟨i4, hi4⟩
  have nv : i4.val = v6NextHeader (wire p.val) := hi4
  have h48 : ipv6.HEADER + 8#usize = ok 48#usize := by
    obtain ⟨v, hv, hvv⟩ := ok_of_spec (Usize.add_spec (x := ipv6.HEADER) (y := 8#usize) (by rw [ProtoIp.ipv6_HEADER_eq]; scalar_tac))
    have : v = 48#usize := UScalar.eq_of_val_eq (by rw [hvv, ProtoIp.ipv6_HEADER_eq]; rfl)
    rw [hv, this]
  rw [h48]; simp only [bind_ok]
  split
  · rename_i hcand
    simp only [Bool.and_eq_true, decide_eq_true_eq, ProtoIp.ipv6_HOP_BY_HOP_eq] at hcand
    obtain ⟨⟨hb0, hnh0⟩, hge48⟩ := hcand
    have pl0 : v6PayloadLength (wire p.val) = 0 := by rw [← bv, hb0]; rfl
    have nh0 : v6NextHeader (wire p.val) = nhHopByHop := by rw [← nv, hnh0]; rfl
    have h41 : ipv6.HEADER + 1#usize = ok 41#usize := by
      obtain ⟨v, hv, hvv⟩ := ok_of_spec (Usize.add_spec (x := ipv6.HEADER) (y := 1#usize) (by rw [ProtoIp.ipv6_HEADER_eq]; scalar_tac))
      have : v = 41#usize := UScalar.eq_of_val_eq (by rw [hvv, ProtoIp.ipv6_HEADER_eq]; rfl)
      rw [hv, this]
    rw [h41]; simp only [bind_ok]
    step with idx_spec p 41#usize (by scalar_tac) as ⟨i8, hi8⟩
    step as ⟨i9, hi9⟩
    step as ⟨i10, hi10⟩
    step as ⟨hbh_end, hhbh⟩
    have hev : hbh_end.val = 48 + 8 * byteAt (wire p.val) 41 := by
      rw [hhbh, hi10, hi9, U8.cast_Usize_val_eq, hi8]
    split
    · rename_i hge
      have hfitH : (wire p.val).length ≥ 48 + 8 * byteAt (wire p.val) 41 := by
        rw [hb, ← hev]; scalar_tac
      have h42 : ipv6.HEADER + 2#usize = ok 42#usize := by
        obtain ⟨v, hv, hvv⟩ := ok_of_spec (Usize.add_spec (x := ipv6.HEADER) (y := 2#usize) (by rw [ProtoIp.ipv6_HEADER_eq]; scalar_tac))
        have : v = 42#usize := UScalar.eq_of_val_eq (by rw [hvv, ProtoIp.ipv6_HEADER_eq]; rfl)
        rw [hv, this]
      rw [h42]; simp only [bind_ok]
      have hopt := options_spec hrep p 42#usize hbh_end 0#usize .HopByHop true (by simp) 40 (by scalar_tac)
        (by show 42 ≤ hbh_end.val; omega)
      apply WP.spec_bind hopt
      intro r hr
      have hseg : seg (wire p.val) 42 hbh_end.val = slice (wire p.val) 42 (6 + 8 * byteAt (wire p.val) 41) := by
        rw [slice_seg, show 42 + (6 + 8 * byteAt (wire p.val) 41) = hbh_end.val by omega]
      have hearly_eq : v6EarlyHbhError cfg (wire p.val) =
          (walkOptions cfg true 40 0 42 (seg (wire p.val) 42 hbh_end.val)).stop := by
        unfold v6EarlyHbhError
        simp only [pl0, nh0, hfitH, and_self, ↓reduceIte, hseg]
      have hearly_lim_eq : v6EarlyHbhLimit cfg 8 (wire p.val) =
          match optionLimitStop 8 42 0 0 (seg (wire p.val) 42 hbh_end.val) with
          | some at' =>
            if optionErrorBefore at' (walkOptions cfg true 40 0 42 (seg (wire p.val) 42 hbh_end.val)).stop
            then none else some at'
          | none => none := by
        unfold v6EarlyHbhLimit
        split
        · rw [← hseg]; rfl
        · rename_i hn; exact (hn ⟨pl0, nh0, hfitH⟩).elim
      cases r with
      | Ok _ =>
        simp only [OptRel] at hr
        rw [show (0#usize : Usize).val = 0 from rfl, show (42#usize : Usize).val = 42 from rfl] at hr
        obtain ⟨hstop, hlim⟩ := hr
        rw [hstop] at hearly_eq
        rw [hlim] at hearly_lim_eq
        exact decode_tail_spec hrep hup p base i4 h40' v6 bv nv hearly_eq hearly_lim_eq
      | Err e =>
        cases e with
        | OptionLimit q =>
          simp only [OptRel] at hr
          rw [show (0#usize : Usize).val = 0 from rfl, show (42#usize : Usize).val = 42 from rfl] at hr
          obtain ⟨hlim, hbef⟩ := hr
          rw [hlim] at hearly_lim_eq
          simp only [hbef, Bool.false_eq_true, ↓reduceIte] at hearly_lim_eq
          simp only [WP.spec_ok]
          unfold ipv6OptionLimitAt
          simp only [show ¬ ((wire p.val).length < 40 ∨ v6Version (wire p.val) ≠ 6) by omega,
            ↓reduceIte, hearly_lim_eq]
        | Truncated | BadVersion | ExtOverrun _ | FragmentCut _ | OptionOverrun _
        | OptionUnrecognized _ _ | HopByHopMisplaced _ | RoutingUnrecognized _
        | FragmentMisaligned | FragmentTooLong _ | FirstFragmentIncomplete
        | IpsecMalformed _ _ | JumboMalformed _ =>
          simp only [OptRel, spec6] at hr
          rw [show (0#usize : Usize).val = 0 from rfl, show (42#usize : Usize).val = 42 from rfl] at hr
          obtain ⟨hstop, hlim⟩ := hr
          rw [hstop] at hearly_eq
          have hn := wo_ne (cfg := cfg) true 40 0 (hbh_end.val - 42) 42 (seg (wire p.val) 42 hbh_end.val)
            (by rw [seg_length _ _ _ (by omega)])
          rw [hstop] at hn
          have hlim_none : v6EarlyHbhLimit cfg 8 (wire p.val) = none := by
            rw [hearly_lim_eq]
            cases hls : optionLimitStop 8 42 0 0 (seg (wire p.val) 42 hbh_end.val) with
            | none => rfl
            | some rej => rw [hls] at hlim; simp [hlim]
          simp only [WP.spec_ok, spec6]
          refine ⟨hasError_of_early _ _ (by rw [hb]; exact h40') v6 hearly_eq
            (fun h => hn.1 (by rw [h])) (fun h => hn.2 (by rw [h])), ?_,
            fun _ _ h => by
              first
              | cases h; done
              | cases h; exact (walkOptions_stop_ne_ipsec _ _ _ _ _ _ _ hstop).elim⟩
          unfold ipv6OptionLimitAt
          simp only [show ¬ ((wire p.val).length < 40 ∨ v6Version (wire p.val) ≠ 6) by omega,
            ↓reduceIte, hlim_none, hearly_eq, ne_eq, reduceCtorEq, not_false_eq_true, true_or]
    · rename_i hlt
      have hshort : ¬ (wire p.val).length ≥ 48 + 8 * byteAt (wire p.val) 41 := by
        rw [hb, ← hev]; scalar_tac
      have hearly : v6EarlyHbhError cfg (wire p.val) = none := by
        unfold v6EarlyHbhError
        exact ite_eq_right_of_eq_false _ _ (eq_false fun hc => hshort hc.2.2)
      have hearly_lim : v6EarlyHbhLimit cfg 8 (wire p.val) = none := by
        unfold v6EarlyHbhLimit
        exact ite_eq_right_of_eq_false _ _ (eq_false fun hc => hshort hc.2.2)
      exact decode_tail_spec hrep hup p base i4 h40' v6 bv nv hearly hearly_lim
  · rename_i hnocand
    have hno : ¬ (v6PayloadLength (wire p.val) = 0 ∧ v6NextHeader (wire p.val) = nhHopByHop ∧
        (wire p.val).length ≥ 48 + 8 * byteAt (wire p.val) 41) := by
      intro hc
      apply hnocand
      simp only [Bool.and_eq_true, decide_eq_true_eq, ProtoIp.ipv6_HOP_BY_HOP_eq]
      refine ⟨⟨UScalar.eq_of_val_eq (by rw [bv, hc.1]; rfl),
        UScalar.eq_of_val_eq (by rw [nv, hc.2.1]; rfl)⟩, ?_⟩
      have : 48 ≤ p.length := by rw [← hb]; omega
      scalar_tac
    have hearly : v6EarlyHbhError cfg (wire p.val) = none := by
      unfold v6EarlyHbhError; exact ite_eq_right_of_eq_false _ _ (eq_false hno)
    have hearly_lim : v6EarlyHbhLimit cfg 8 (wire p.val) = none := by
      unfold v6EarlyHbhLimit; exact ite_eq_right_of_eq_false _ _ (eq_false hno)
    exact decode_tail_spec hrep hup p base i4 h40' v6 bv nv hearly hearly_lim

include hrep hup in
/-- `decode` against `ipv6Walk`, `ipv6Meaning`, and `ipv6OptionLimitAt`, in the
package's own terms. -/
theorem decode_spec (p : Slice U8) :
    ipv6.decode inst p ⦃ r => match r with
      | .Ok k => (ipv6Walk cfg (wire p.val)).result = .ok (tailSpec k.tail) ∧
          40 ≤ (wire p.val).length ∧ 40 + v6PacketPayloadLength (wire p.val) ≤ (wire p.val).length ∧
          v6Version (wire p.val) = 6 ∧ k.end.val = 40 + v6PacketPayloadLength (wire p.val) ∧
          k.source.val = v6Src (wire p.val) ∧ k.destination.val = v6Dst (wire p.val) ∧
          v6EarlyHbhError cfg (wire p.val) = none ∧
          ipv6OptionLimitAt cfg 8 (wire p.val) = none
      | .Err (.OptionLimit q) => ipv6OptionLimitAt cfg 8 (wire p.val) = some q.val
      | .Err e =>
          (match spec6 e with | some err => Ipv6HasError cfg (wire p.val) err | none => False) ∧
          ipv6OptionLimitAt cfg 8 (wire p.val) = none ⦄ := by
  apply WP.spec_mono (decode_all hrep hup p)
  intro r shown
  cases r with
  | Ok k =>
    obtain ⟨result, len, fits, version, ends, source, destination, early, hlim, -⟩ := shown
    exact ⟨result, len, fits, version, ends, source, destination, early, hlim⟩
  | Err e => cases e <;> first | exact shown | exact ⟨shown.1, shown.2.1⟩

include hrep hup in
/-- What an accepted packet shows about its walk. -/
theorem decode_shows (p : Slice U8) {k : ipv6.Packet} (run : ipv6.decode inst p = ok (.Ok k)) : DecodeShows inst cfg p k := by
  have shown := decode_all hrep hup p
  rw [run, WP.spec_ok] at shown
  obtain ⟨-, -, -, -, -, -, -, -, -, walked⟩ := shown
  exact walked

include hrep hup in
/-- What a packet refused for a malformed AH or ESP shows about its walk. -/
theorem decode_malformed (p : Slice U8) {at_ field : Usize}
    (run : ipv6.decode inst p = ok (.Err (.IpsecMalformed at_ field))) : DecodeMalformed cfg p field := by
  have shown := decode_all hrep hup p
  rw [run, WP.spec_ok] at shown
  exact shown.2.2 at_ field rfl

/-- **The IPv6 packet over a slice.** `ipv6::decode` over the octets the link
hands up, for a node that recognizes no option beyond Pad1, PadN, Router
Alert and Jumbo Payload and hands every upper-layer protocol to its caller:
it refuses a packet that breaks a rule of RFC 8200 sections 3 and 4
(RFC 2675, RFC 4302, RFC 4303, RFC 7112 for the headers they define), naming
that rule (`Ipv6HasError`), or that breaks the receive option limits
(`ipv6OptionLimitAt`, RFC 8504 section 5.3 / RFC 4942 section 2.1.9.5 / Linux
`net/ipv6/exthdrs.c` `ip6_parse_tlv` and `include/net/ipv6.h`
`IP6_DEFAULT_MAX_HBH_OPTS_CNT` / `IP6_DEFAULT_MAX_DST_OPTS_CNT`: more than 8
non-padding options, more than 7 consecutive padding octets, or nonzero PadN
data); and it accepts a packet only with its meaning (`ipv6Meaning`), within
those limits (`ipv6OptionLimitAt = none`), where the walk over its headers
ends, the end of its payload and its addresses. -/
theorem ipv6_packet_decode (p : Slice U8) :
    ipv6.decode ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p ⦃ r =>
      match r with
      | .Ok k =>
        ∃ m, ipv6Meaning ⟨fun _ => false, fun _ => true, fun _ => 0⟩ (wire p.val) = some m ∧
          m.tail = (match k.tail with
            | .Upper pr a => .upper pr.val a.val
            | .Ipsec pr a => .ipsec pr.val a.val
            | .NoNext a => .noNext a.val
            | .Fragment a => .fragmentData (a.val + 8)) ∧
          k.end.val = 40 + v6PacketPayloadLength (wire p.val) ∧
          k.source.val = v6Src (wire p.val) ∧ k.destination.val = v6Dst (wire p.val) ∧
          ipv6OptionLimitAt ⟨fun _ => false, fun _ => true, fun _ => 0⟩ 8 (wire p.val) = none
      | .Err .Truncated =>
        Ipv6HasError ⟨fun _ => false, fun _ => true, fun _ => 0⟩ (wire p.val) .truncated
      | .Err .BadVersion =>
        Ipv6HasError ⟨fun _ => false, fun _ => true, fun _ => 0⟩ (wire p.val) .badVersion
      | .Err (.ExtOverrun q) =>
        Ipv6HasError ⟨fun _ => false, fun _ => true, fun _ => 0⟩ (wire p.val) (.extOverrun q.val)
      | .Err (.FragmentCut q) =>
        Ipv6HasError ⟨fun _ => false, fun _ => true, fun _ => 0⟩ (wire p.val) (.fragmentCut q.val)
      | .Err (.OptionOverrun q) =>
        Ipv6HasError ⟨fun _ => false, fun _ => true, fun _ => 0⟩ (wire p.val) (.optionOverrun q.val)
      | .Err (.OptionUnrecognized q a) =>
        Ipv6HasError ⟨fun _ => false, fun _ => true, fun _ => 0⟩ (wire p.val) (.optionUnrecognized q.val a.val)
      | .Err (.OptionLimit q) =>
        ipv6OptionLimitAt ⟨fun _ => false, fun _ => true, fun _ => 0⟩ 8 (wire p.val) = some q.val
      | .Err (.HopByHopMisplaced q) =>
        Ipv6HasError ⟨fun _ => false, fun _ => true, fun _ => 0⟩ (wire p.val) (.hopByHopMisplaced q.val)
      | .Err (.RoutingUnrecognized q) =>
        Ipv6HasError ⟨fun _ => false, fun _ => true, fun _ => 0⟩ (wire p.val) (.routingUnrecognized q.val)
      | .Err .FragmentMisaligned =>
        Ipv6HasError ⟨fun _ => false, fun _ => true, fun _ => 0⟩ (wire p.val) .fragmentMisaligned
      | .Err (.FragmentTooLong q) =>
        Ipv6HasError ⟨fun _ => false, fun _ => true, fun _ => 0⟩ (wire p.val) (.fragmentTooLong q.val)
      | .Err .FirstFragmentIncomplete =>
        Ipv6HasError ⟨fun _ => false, fun _ => true, fun _ => 0⟩ (wire p.val) .firstFragmentIncomplete
      | .Err (.IpsecMalformed q _) =>
        Ipv6HasError ⟨fun _ => false, fun _ => true, fun _ => 0⟩ (wire p.val) (.ipsecMalformed q.val)
      | .Err (.JumboMalformed q) =>
        Ipv6HasError ⟨fun _ => false, fun _ => true, fun _ => 0⟩ (wire p.val) (.jumboMalformed q.val) ⦄ := by
  apply WP.spec_mono (decode_spec receiver_represents receiver_upper p)
  intro r hr
  cases r with
  | Ok k =>
    obtain ⟨hres, h40, hfit, v6, he, hs, hd, -, hlim⟩ := hr
    have hc : (wire p.val).length ≥ 40 ∧ (wire p.val).length ≥ 40 + v6PacketPayloadLength (wire p.val) ∧
        v6Version (wire p.val) = 6 := ⟨h40, hfit, v6⟩
    unfold ipv6Meaning
    simp only [hc, and_self, ↓reduceIte]
    change ∃ m, (match (ipv6Walk C (wire p.val)).result with
      | .ok tail => some _
      | .error _ => none) = some m ∧ _
    rw [hres]
    refine ⟨_, rfl, ?_, he, hs, hd, hlim⟩
    rcases k with ⟨ke, kt, kf, ks, kd⟩
    cases kt <;> rfl
  | Err e =>
    cases e with
    | OptionLimit q => exact hr
    | Truncated | BadVersion | ExtOverrun _ | FragmentCut _ | OptionOverrun _
    | OptionUnrecognized _ _ | HopByHopMisplaced _ | RoutingUnrecognized _
    | FragmentMisaligned | FragmentTooLong _ | FirstFragmentIncomplete
    | IpsecMalformed _ _ | JumboMalformed _ => exact hr.1

include hrep in
/-- One option, other than Pad1 and PadN, of `data` octets of data at `at'`:
the check stops where `walkOptions` stops. -/
theorem option_spec (p : Slice U8) (at' data base : Usize) (hbh : Bool)
    (hd : at'.val + 2 + data.val ≤ p.length)
    (hnp : byteAt (wire p.val) at'.val ≠ 1) :
    ipv6.option inst p at' data hbh base ⦃ r => match r with
      | .Ok _ => optStop cfg hbh base.val at'.val (byteAt (wire p.val) at'.val) data.val
          (seg (wire p.val) (at'.val + 2) (at'.val + 2 + data.val)) = none
      | .Err (.OptionLimit _) => False
      | .Err e => optStop cfg hbh base.val at'.val (byteAt (wire p.val) at'.val) data.val
          (seg (wire p.val) (at'.val + 2) (at'.val + 2 + data.val)) = spec6 e ⦄ := by
  exact Ipv6WalkInternal.option_spec hrep p at' data base hbh hd hnp

end Ipv6Walk
