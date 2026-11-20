import IpRustSend4Whole
import IpGood
import IpRustEncode
import IpRustStep

/-! # Sending the oldest waiting ICMP message (`emitIcmp`), IPv4

`send.Ip.emit_icmp` (`src/send.rs`) looks at the oldest waiting message. With
no next hop for it (`IpSpec.IcmpRoute`) it hands the message up refused
(`refuse_first`, `Transition.emitIcmpNoRoute`), and so it does with an IPv4
message too large to go whole and not marked to go in fragments
(`first_too_large`, `Transition.emitIcmpTooLarge`); otherwise it encodes it
(`encode_first`) and sends it whole (`transmit` with the ICMP header,
`Transition.emitIcmp4`) or in fragments (`Transition.emitIcmp4Fragments`).

The routing test reads the message's options. The Rust copies the first 40
octets and walks them as they stand (`strict_route4`); the spec reads
`optionList 40` of the options as queued. The two agree on an area of at most
40 octets whose padded form a sender may originate (`OptionsOk`): a fact of
every message the spec queues (the reflected options of an Echo Reply, the
empty options of an error): `Kept.icmpOptions4` (`Kept.optionsOk`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ip
open TableProofs (ok_of_spec)
open FictionetSpec.Ip (byteAt)

namespace IpRust

/-! ## The options of a queued IPv4 message -/

/-- What every queued ICMP message's options satisfy: at most 40 octets
(RFC 791 3.1: the options end with the header, at most 60 octets; an ICMPv6
message has none), and for IPv4 an area a sender may originate once padded
(RFC 791 3.1) and a whole datagram of at most 65,535 octets (RFC 791 3.1,
Total Length). -/
def OptionsOk (o : IpSpec.IcmpOutgoing) : Prop :=
  o.options.length ≤ 40 ∧
  (o.ipv6 = false →
    (∀ e, ¬ FictionetSpec.Ip.Ipv4OptionsError (padArea o.options) e true) ∧
    IpSpec.SecurityOk (padArea o.options) ∧
    ∀ payload, IpSpec.IcmpEncoded o payload →
      20 + 4 * ((o.options.length + 3) / 4) + payload.length ≤ 65535)

/-- The options a message's request carries are the message's, padded the
same way. -/
theorem padded_request (o : IpSpec.IcmpOutgoing) (payload : List UInt8) :
    IpSpec.paddedOptions4 (o.request payload) = padArea o.options := rfl

/-- Every queued message satisfies `OptionsOk`: it is `Kept.icmpOptions4`
(`IpSpec.optionArea4` is `padArea`). -/
theorem Kept.optionsOk {cfg : IpSpec.Config} {m : IpSpec.Machine} (kept : IpSpec.Kept cfg m)
    {o : IpSpec.IcmpOutgoing} (mem : o ∈ m.icmpTransmitted) : OptionsOk o :=
  kept.icmpOptions4 o mem

/-! ## The strict-route walk on an area as it stands

`strict_route4` walks to `L`. Octets past `L` that are zero change nothing:
the walk stops at an End of Option List. -/

theorem anyKind_extend (P : List UInt8) (L L' k : Nat) (le : L ≤ L') (k0 : k ≠ 0)
    (zero : ∀ i, L ≤ i → i < L' → byteAt P i = 0) :
    ∀ n o, L' - o = n → anyKind P L k o = anyKind P L' k o := by
  have unf : ∀ M o, anyKind P M k o =
      if o < M then (byteAt P o == k) || anyKind P M k (endNat P M o) else false := by
    intro M o
    rw [anyKind]
    simp only [dite_eq_ite]
  have stop : ∀ M, anyKind P M k M = false := by
    intro M; rw [unf, ite_no (by omega)]
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro o hn
  by_cases lt : o < L
  · have lt' : o < L' := by omega
    rw [unf L, unf L', ite_yes lt, ite_yes lt']
    congr 1
    by_cases b0 : byteAt P o = 0
    · have e1 : endNat P L o = L := by simp [endNat, b0]
      have e2 : endNat P L' o = L' := by simp [endNat, b0]
      rw [e1, e2, stop, stop]
    by_cases b1 : byteAt P o = 1
    · have e1 : endNat P L o = o + 1 := by simp [endNat, b1]
      have e2 : endNat P L' o = o + 1 := by simp [endNat, b1]
      rw [e1, e2]
      exact ih _ (by omega) _ rfl
    by_cases s2 : byteAt P (o + 1) < 2
    · have e1 : endNat P L o = L := by simp [endNat, b0, b1, s2]
      have e2 : endNat P L' o = L' := by simp [endNat, b0, b1, s2]
      rw [e1, e2, stop, stop]
    · have e1 : endNat P L o = o + byteAt P (o + 1) := by simp [endNat, b0, b1, s2]
      have e2 : endNat P L' o = o + byteAt P (o + 1) := by simp [endNat, b0, b1, s2]
      rw [e1, e2]
      exact ih _ (by omega) _ rfl
  · by_cases lt' : o < L'
    · have z := zero o (by omega) lt'
      have e : endNat P L' o = L' := by simp [endNat, z]
      rw [unf L, unf L', ite_no lt, ite_yes lt', e, stop, z]
      simp [Ne.symm k0]
    · rw [unf L, unf L', ite_no lt, ite_no lt']

/-- The copy loop of `icmp_routable`: positions `20 + j` for `k ≤ j < len`
take the wanted octets, the others stay. -/
theorem icmp_routable_loop_spec (wanted : Array U8 40#usize) (len : Usize) (hl : len.val ≤ 40) :
    ∀ n (k : Usize) (area : Array U8 72#usize), len.val - k.val = n → k.val ≤ len.val →
      ∃ a, send.Ip.icmp_routable_loop wanted len area k = ok a ∧
        ∀ j, a.val[j]? = if 20 + k.val ≤ j ∧ j < 20 + len.val then wanted.val[j - 20]?
          else area.val[j]? := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro k area hn kle
    unfold send.Ip.icmp_routable_loop
    by_cases go : k < len
    · rw [ite_yes go]
      have kv : k.val < len.val := (UScalar.lt_equiv _ _).mp go
      obtain ⟨v, hv, hvv⟩ := ok_of_spec (Array.index_usize_spec wanted k (by scalar_tac))
      obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (Usize.add_spec (x := 20#usize) (y := k)
        (by scalar_tac))
      have i1v : i1.val = 20 + k.val := by scalar_tac
      obtain ⟨a, ha, hav⟩ := ok_of_spec (Array.update_spec area i1 v (by scalar_tac))
      obtain ⟨next, hnext, hnextv⟩ := ok_of_spec (Usize.add_spec
        (x := k) (y := 1#usize) (by scalar_tac))
      have nv : next.val = k.val + 1 := by scalar_tac
      rw [hv, bind_ok, hi1, bind_ok, ha, bind_ok, hnext, bind_ok]
      obtain ⟨r, hr, hrv⟩ := ih (len.val - next.val) (by omega) next a rfl (by omega)
      refine ⟨r, hr, fun j => ?_⟩
      rw [hrv j, nv, hav, Array.set_val_eq]
      by_cases eq : j = 20 + k.val
      · subst j
        have al : area.val.length = 72 := by simp
        have wl : wanted.val.length = 40 := by simp
        rw [ite_no (by omega), ite_yes ⟨le_rfl, by omega⟩, i1v,
          List.getElem?_set_self (by omega), hvv, Nat.add_sub_cancel_left,
          List.getElem?_eq_getElem (by omega)]
      · rw [List.getElem?_set_ne (by rw [i1v]; omega)]
        by_cases inside : 20 + (k.val + 1) ≤ j ∧ j < 20 + len.val
        · rw [ite_yes inside, ite_yes ⟨by omega, inside.2⟩]
        · rw [ite_no inside, ite_no (fun c => inside ⟨by omega, c.2⟩)]
    · rw [ite_no go]
      have stop : k.val = len.val := by
        have := mt (UScalar.lt_equiv k len).mpr go
        omega
      refine ⟨area, rfl, fun j => ?_⟩
      rw [ite_no (by omega)]

/-- The area `icmp_routable` walks, `P`, is twenty zero octets, the asked
options `A` padded with zeros, then zeros; the walk to the end of `A` and
the walk to the end of the padding meet the same kinds. -/
theorem area_padded (P A : List UInt8) (len : Nat) (hA : A.length = len) (h40 : len ≤ 40)
    (hP : P.length = 72)
    (get : ∀ j, P[j]? = if 20 ≤ j ∧ j < 20 + len then A[j - 20]? else
      if j < 72 then some 0 else none) :
    P = P.take 20 ++ padArea A ++ P.drop (20 + (padArea A).length) := by
  have pl := padArea_length A
  rw [hA] at pl
  apply List.ext_getElem?
  intro j
  have t20 : (P.take 20).length = 20 := by simp [hP]
  by_cases j20 : j < 20
  · rw [List.append_assoc, List.getElem?_append_left (by rw [t20]; exact j20),
      List.getElem?_take, ite_yes j20]
  rw [List.append_assoc, List.getElem?_append_right (by omega), t20]
  by_cases jp : j - 20 < (padArea A).length
  · rw [List.getElem?_append_left jp, get j]
    unfold padArea
    by_cases jl : j < 20 + len
    · rw [ite_yes ⟨by omega, jl⟩, List.getElem?_append_left (by omega)]
    · rw [ite_no (fun c => jl c.2), ite_yes (by omega), List.getElem?_append_right (by omega),
        List.getElem?_replicate, ite_yes (by omega)]
  · rw [List.getElem?_append_right (by omega), List.getElem?_drop]
    congr 1
    omega

theorem octet_zero : octet 0#u8 = 0 := rfl

/-! ## Whether the oldest message has a next hop -/

section Route

variable {B : Type} (bytes : B → List U8)

/-- `next_hop` finds a hop exactly when the spec has one. -/
theorem next_hop_isSome {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    (src dst : fictionet_core.net.header.Address) (t : U8) (fam : isV6 src = isV6 dst) :
    ∃ x, send.Ip.next_hop inst s src dst t = ok x ∧
      (x.isSome = true ↔ ∃ hop routes, IpSpec.NextHop (conf s.config Q S F H) m (isV6 dst)
        (addr src) (addr dst) t.val hop routes) := by
  obtain ⟨x, hx, spec⟩ := next_hop_spec bytes inst s m rel src dst t fam
  refine ⟨x, hx, ?_⟩
  rcases x with _ | h
  · simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_exists]
    intro hop routes nh
    exact spec (routable_of_nextHop nh)
  · simp only [Option.isSome_some, true_iff]
    exact ⟨_, _, spec.1⟩

/-- The Strict Source Route test of `icmp_routable` on the options of a
message that satisfies `OptionsOk`: the walk over the first 40 octets as
they stand finds kind 137 exactly when `optionList 40` of the options lists
a Strict Source Route. -/
theorem strict_area_spec {Draft : Type} (inst : buffer.Buffer B Draft)
    {draft : Draft → List U8} (laws : BufferLaws bytes inst draft)
    (opts : types.Held B) (hin : HeldIn bytes opts) (h40 : (held bytes opts).length ≤ 40)
    (valid : ∀ e, ¬ FictionetSpec.Ip.Ipv4OptionsError (padArea (held bytes opts)) e true)
    (sec : IpSpec.SecurityOk (padArea (held bytes opts))) :
    ∃ sl wanted len area,
      types.Held.bytes inst.coreconvertAsRefSelfSliceU8Inst opts = ok sl ∧
      send.options_of sl = ok (wanted, len) ∧
      send.Ip.icmp_routable_loop wanted len (Array.repeat 72#usize 0#u8) 0#usize = ok area ∧
      len.val ≤ 40 ∧
      anyKind (octets area.val) (20 + len.val) 137 20 =
        (IpSpec.optionList 40 (held bytes opts)).any (fun p => byteAt p 0 == 137) := by
  obtain ⟨sl, hsl, hslv⟩ := held_bytes bytes laws opts hin
  obtain ⟨wanted, len, hw, l40, hwv⟩ := options_of_spec sl
  have sll : sl.val.length = (held bytes opts).length := by rw [← hslv, octets_length]
  have wl : wanted.val.length = 40 := by simp
  have lenv : len.val = sl.val.length := by
    have := congrArg List.length hwv
    simp only [List.length_take, wl] at this
    omega
  have slw : sl.val = wanted.val.take len.val := by
    rw [hwv, List.take_of_length_le (by omega)]
  obtain ⟨area, ha, hav⟩ := icmp_routable_loop_spec wanted len l40 _ 0#usize
    (Array.repeat 72#usize 0#u8) rfl (by simp)
  refine ⟨sl, wanted, len, area, hsl, hw, ha, l40, ?_⟩
  set A := held bytes opts with hAdef
  have Alen : A.length = len.val := by rw [← sll, lenv]
  set P := octets area.val with hPdef
  have Plen : P.length = 72 := by simp [hPdef, octets, area.property]
  have get : ∀ j, P[j]? = if 20 ≤ j ∧ j < 20 + len.val then A[j - 20]? else
      if j < 72 then some 0 else none := by
    intro j
    have z0 : (0#usize : Usize).val = 0 := rfl
    rw [hPdef, octets, List.getElem?_map, hav j, z0, Nat.add_zero]
    by_cases inside : 20 ≤ j ∧ j < 20 + len.val
    · rw [ite_yes inside, ite_yes inside, ← hslv, slw]
      simp only [octets, List.getElem?_map, List.getElem?_take, ite_yes (by omega : j - 20 < len.val)]
    · rw [ite_no inside, ite_no inside, Array.repeat_val, List.getElem?_replicate]
      by_cases j72 : j < 72
      · rw [ite_yes (by simpa using j72), ite_yes j72]; rfl
      · rw [ite_no (by simpa using j72), ite_no j72]; rfl
  have pl := padArea_length A
  rw [Alen] at pl
  have ext := anyKind_extend P (20 + len.val) (20 + (padArea A).length) 137 (by omega)
    (by decide) (fun i lo hi => by
      have g := get i
      rw [ite_no (fun c => by omega), ite_yes (by omega)] at g
      simp [byteAt, g]) _ 20 rfl
  rw [ext]
  have dec := area_padded P A len.val Alen l40 Plen get
  have X20 : (P.take 20).length = 20 := by simp [Plen]
  have framed : framedFrom (P.take 20 ++ padArea A ++ P.drop (20 + (padArea A).length))
      (20 + (padArea A).length) 20 := by
    have L72 : 20 + (padArea A).length ≤
        (P.take 20 ++ padArea A ++ P.drop (20 + (padArea A).length)).length := by
      rw [← dec, Plen]; omega
    have areaEq := area_mid (P.take 20) (padArea A) (P.drop (20 + (padArea A).length)) X20
    obtain ⟨-, f⟩ := walk_top _ _ L72
    rw [areaEq] at f
    exact f ⟨valid, sec⟩
  have := anyKind_optionList P A (P.drop (20 + (padArea A).length)) 137 (by decide) (by decide)
    (by omega) (by omega) framed
  rw [← dec] at this
  exact this

set_option linter.unusedSimpArgs false in
/-- `icmp_routable`: true exactly when the spec has a next hop for the
message (`IpSpec.IcmpRoute`): a route, and for IPv4 a destination other than
{0, ..} and loopback, and the first hop of a Strict Source Route directly
reachable. -/
theorem icmp_routable_spec {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    {draft : Draft → List U8} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    (o : engine.IcmpOutgoing B) (inside : OutgoingIn bytes o)
    (ok4 : OptionsOk (outgoing bytes o)) :
    ∃ b, send.Ip.icmp_routable inst s o = ok b ∧
      (b = true ↔ ∃ hop routes,
        IpSpec.IcmpRoute (conf s.config Q S F H) m (outgoing bytes o) hop routes) := by
  have fam : isV6 o.source = isV6 o.destination := inside.2.2.2.2.1
  obtain ⟨x, hx, xiff⟩ := next_hop_isSome bytes inst s m rel o.source o.destination o.tos fam
  have v6 := outgoing_ipv6 bytes o
  have vs : (outgoing bytes o).source = addr o.source := rfl
  have vd : (outgoing bytes o).destination = addr o.destination := rfl
  have vt : (outgoing bytes o).tos = o.tos.val := rfl
  have vo : (outgoing bytes o).options = held bytes o.options := rfl
  unfold IpSpec.IcmpRoute
  rw [vs, vd, vt, vo, v6]
  cases hd : o.destination with
  | V6 d =>
    cases hs : o.source with
    | V4 s4 => rw [hs, hd] at fam; simp [isV6] at fam
    | V6 s6 =>
      rw [hs, hd] at hx xiff
      refine ⟨x.isSome, ?_, ?_⟩
      · unfold send.Ip.icmp_routable
        simp only [hs, hd, hx, bind_ok, is_some_eq]
      · rw [xiff]
        constructor
        · rintro ⟨hop, routes, nh⟩
          exact ⟨hop, routes, nh, fun c => absurd c.1 (by simp [isV6]),
            fun c => absurd c (by simp [isV6])⟩
        · rintro ⟨hop, routes, nh, -, -⟩
          exact ⟨hop, routes, nh⟩
  | V4 d =>
    cases hs : o.source with
    | V6 s6 => rw [hs, hd] at fam; simp [isV6] at fam
    | V4 sa =>
      have four : (outgoing bytes o).ipv6 = false := by rw [v6, hd]; rfl
      obtain ⟨valid, sec, -⟩ := ok4.2 four
      have o40 := ok4.1
      rw [vo] at o40 valid sec
      obtain ⟨i, hi, hiv⟩ := shift24 d
      obtain ⟨sl, wanted, len, area, hsl, hw, ha, l40, strict⟩ :=
        strict_area_spec bytes inst laws o.options inside.1 o40 valid sec
      obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (Usize.add_spec (x := 20#usize) (y := len)
        (by scalar_tac))
      have i1v : i1.val = 20 + len.val := by scalar_tac
      have sr := strict_route4_spec area.to_slice i1 (by omega)
      rw [Array.val_to_slice, i1v, strict] at sr
      rw [hs, hd] at hx xiff
      have xiff' : x.isSome = true ↔ ∃ hop routes, IpSpec.NextHop (conf s.config Q S F H) m
          false (a4 sa) (a4 d) o.tos.val hop routes := xiff
      have addrs : addr (fictionet_core.net.header.Address.V4 sa) = a4 sa ∧ addr (fictionet_core.net.header.Address.V4 d) = a4 d :=
        ⟨rfl, rfl⟩
      have fv : isV6 (fictionet_core.net.header.Address.V4 d) = false := rfl
      rw [addrs.1, addrs.2, fv]
      refine ⟨if (IpSpec.thisNetwork4 (a4 d) || IpSpec.loopback4 (a4 d)) = true then false
        else if ((IpSpec.optionList 40 (held bytes o.options)).any (fun p => byteAt p 0 == 137) &&
          !IpSpec.reachable4 (conf s.config Q S F H) (a4 sa) (a4 d)) = true then false
        else x.isSome, ?_, ?_⟩
      · unfold send.Ip.icmp_routable
        simp only [hs, hd, hi, loopback4_spec, bind_ok, this_zero d i hiv]
        by_cases bad : (IpSpec.thisNetwork4 (a4 d) || IpSpec.loopback4 (a4 d)) = true
        · simp [bad]
        · simp only [bad, ↓reduceIte, Bool.false_eq_true]
          simp [hsl, hw, ha, full_slice, hi1, sr, reachable4_spec, hx, is_some_eq]
          generalize IpSpec.reachable4 (conf s.config Q S F H) (a4 sa) (a4 d) = R
          by_cases hE : ∃ x ∈ IpSpec.optionList 40 (held bytes o.options), byteAt x 0 = 137 <;>
            cases R <;> simp [hE]
      · constructor
        · intro hb
          by_cases bad : (IpSpec.thisNetwork4 (a4 d) || IpSpec.loopback4 (a4 d)) = true
          · rw [ite_yes bad] at hb; cases hb
          rw [ite_no bad] at hb
          by_cases st : ((IpSpec.optionList 40 (held bytes o.options)).any
              (fun p => byteAt p 0 == 137) &&
              !IpSpec.reachable4 (conf s.config Q S F H) (a4 sa) (a4 d)) = true
          · rw [ite_yes st] at hb; cases hb
          rw [ite_no st] at hb
          obtain ⟨hop, routes, nh⟩ := xiff'.mp hb
          refine ⟨hop, routes, nh, fun c => ?_, fun _ => ?_⟩
          · cases r : IpSpec.reachable4 (conf s.config Q S F H) (a4 sa) (a4 d)
            · exact absurd (by simp [c.2, r]) st
            · rfl
          · simpa [Bool.or_eq_true, not_or] using bad
        · rintro ⟨hop, routes, nh, st, clean⟩
          obtain ⟨t, l⟩ := clean rfl
          have r := xiff'.mpr ⟨hop, routes, nh⟩
          have nb : ¬ (IpSpec.thisNetwork4 (a4 d) || IpSpec.loopback4 (a4 d)) = true := by
            simp [t, l]
          rw [ite_no nb]
          by_cases stB : (IpSpec.optionList 40 (held bytes o.options)).any
              (fun p => byteAt p 0 == 137) = true
          · have reach := st ⟨rfl, stB⟩
            rw [ite_no (by simp [reach])]
            exact r
          · rw [ite_no (by simp [stB])]
            exact r

end Route

/-! ## The refusal of a message with no next hop -/

section Refuse

variable {B : Type} (bytes : B → List U8)

/-- The octets of a waiting message's value before its data: type, code,
the checksum field (zero in the view) and the second word. -/
theorem outgoing_bytes_length (o : engine.IcmpOutgoing B) :
    ([octet o.message.kind, octet o.message.code, 0, 0] ++
      FictionetSpec.Ip.natBytes 4 o.message.rest.val ++ held bytes o.message.data).length =
      8 + (held bytes o.message.data).length := by
  simp [natBytes_length]; omega

/-- A waiting message is charged its addresses, options and data
(`IcmpOutgoing.storage`): its type is one the engine queues, each of which
has an eight-octet header. -/
theorem outgoing_storage_eq (o : engine.IcmpOutgoing B) (inside : OutgoingIn bytes o) :
    (outgoing bytes o).storage = (addr o.source).length + (addr o.destination).length +
      (held bytes o.options).length + (held bytes o.message.data).length := by
  obtain ⟨-, -, kind, -⟩ := inside
  have k0 : byteAt ([octet o.message.kind, octet o.message.code, 0, 0] ++
      FictionetSpec.Ip.natBytes 4 o.message.rest.val ++ held bytes o.message.data) 0 =
      o.message.kind.val := by
    have := byteAt_kind o.message.kind o.message.code 0#u8 0#u8
      (FictionetSpec.Ip.natBytes 4 o.message.rest.val ++ held bytes o.message.data)
    simpa [octet_zero] using this
  simp only [IpSpec.IcmpOutgoing.storage, outgoing]
  rw [message_storage, k0, outgoing_bytes_length]
  unfold QueuedKind at kind
  split
  · rename_i h6
    rw [ite_yes h6] at kind
    rcases kind with k | k | k | k | k <;> simp [k]
  · rename_i h6
    rw [ite_no h6] at kind
    rcases kind with k | k | k | k <;> simp [k]

/-- The value of a waiting message is of a kind the spec queues. -/
theorem outgoing_queued (o : engine.IcmpOutgoing B) (inside : OutgoingIn bytes o) :
    IpSpec.Interface.Queued (outgoing bytes o).message := by
  obtain ⟨-, -, kind, -⟩ := inside
  apply queued_of_kind
  have : o.message.kind.val < 256 := by scalar_tac
  simpa [FictionetSpec.Ip.byteAt, octet_eq, UInt8.toNat_ofNat, Nat.mod_eq_of_lt this] using kind

/-- The one encoding of a waiting message is its eight-octet header and its
data. -/
theorem encoded_length {Draft : Type} {draft : Draft → List U8} {inst : buffer.Buffer B Draft}
    (laws : BufferLaws bytes inst draft) (o : engine.IcmpOutgoing B) (inside : OutgoingIn bytes o)
    {payload : List UInt8} (enc : IpSpec.IcmpEncoded (outgoing bytes o) payload) :
    payload.length = 8 + (held bytes o.message.data).length := by
  obtain ⟨h, -, enc'⟩ := icmp_header_spec bytes laws o inside
  rw [IpSpec.Interface.icmpEncoded_unique (outgoing_queued bytes o inside) enc enc']
  simp [octets]

/-- The machine with the head of the ICMP queue taken out costs the head's
charge less. -/
theorem storage_pop (m : IpSpec.Machine) (o : IpSpec.IcmpOutgoing) (rest : List IpSpec.IcmpOutgoing)
    (h : m.icmpTransmitted = o :: rest) :
    m.storage = { m with icmpTransmitted := rest }.storage + (1 + o.storage) := by
  simp only [IpSpec.Machine.storage, IpSpec.storageList, Admission.charge, h, List.map_cons,
    List.sum_cons]
  omega

set_option maxHeartbeats 1000000 in
/-- `refuse_first`, the head `o` of the ICMP queue: the refusal of the
message's request, whose payload is the message's encoding, replaces the
message (`Transition.emitIcmpNoRoute`). Taken, the successor fits and is
related; refused, the engine is unchanged and the successor does not fit
(the upper queue is full or the budget is spent). -/
theorem refuse_first_spec {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    {draft : Draft → List U8} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    (o : engine.IcmpOutgoing B) (xs : List (engine.IcmpOutgoing B))
    (holds : DequeProofs.Holds s.icmp (o :: xs)) (o40 : (held bytes o.options).length ≤ 40) :
    ∃ r s' payload, send.Ip.refuse_first inst s = ok (r, s') ∧ s'.config = s.config ∧
      HandlesStep s s' ∧ IpSpec.IcmpEncoded (outgoing bytes o) payload ∧
      if r = true then
        ({ m with icmpTransmitted := xs.map (outgoing bytes) }.emit
          (.refused ((outgoing bytes o).request payload))).Fits (conf s.config Q S F H) ∧
        Rel bytes s' ({ m with icmpTransmitted := xs.map (outgoing bytes) }.emit
          (.refused ((outgoing bytes o).request payload)))
      else s' = s ∧ ¬ ({ m with icmpTransmitted := xs.map (outgoing bytes) }.emit
          (.refused ((outgoing bytes o).request payload))).Fits (conf s.config Q S F H) := by
  obtain ⟨rxs, rheld, hm, hin, hfresh⟩ := rel.received
  obtain ⟨ixs, iheld, him, iin⟩ := rel.icmp
  have same := DequeProofs.holds_unique s.icmp ixs (o :: xs) iheld holds
  subst same
  have oin : OutgoingIn bytes o := iin o (by simp)
  obtain ⟨r, hr, payload, enc, hsend, rin⟩ := request_of_spec bytes laws o oin
  have plen := encoded_length bytes laws o oin enc
  have la : (addr o.source).length ≤ 16 := by rw [length_addr]; split <;> omega
  have lb : (addr o.destination).length ≤ 16 := by rw [length_addr]; split <;> omega
  have ld : 8 + (held bytes o.message.data).length ≤ 2 ^ 32 - 1 := oin.2.2.2.2.2
  -- The storage of the successor.
  have hm' : m.icmpTransmitted = outgoing bytes o :: xs.map (outgoing bytes) := by
    rw [him, List.map_cons]
  have st0 := storage_pop m (outgoing bytes o) (xs.map (outgoing bytes)) hm'
  have ost := outgoing_storage_eq bytes o oin
  have refusedStorage : (IpSpec.Output.refused ((outgoing bytes o).request payload)).storage =
      (outgoing bytes o).storage + 8 := by
    have e : (IpSpec.Output.refused ((outgoing bytes o).request payload)).storage =
        (addr o.source).length + (addr o.destination).length + (held bytes o.options).length +
          payload.length := rfl
    rw [e, ost, plen]
    omega
  have outR : output bytes (.Refused r) = .refused ((outgoing bytes o).request payload) := by
    simp only [output, hsend]
  set m0 := { m with icmpTransmitted := xs.map (outgoing bytes) } with hm0
  have stE := storage_emit m0 (.refused ((outgoing bytes o).request payload))
  rw [refusedStorage] at stE
  have mst : m.storage = s.storage.val := rel.storage
  have budget : s.storage.val ≤ s.config.state_budget.val := rel.room
  have small : (addr o.source).length + (addr o.destination).length +
      (held bytes o.options).length + (held bytes o.message.data).length < 2 ^ 64 := by
    omega
  obtain ⟨n, hn, hnv⟩ := Upper.len_spec bytes s rxs rheld
  have rowsM : m.received.length = rxs.length := by rw [hm, List.length_map]
  have emitRows : (m0.emit (.refused ((outgoing bytes o).request payload))).received.length =
      rxs.length + 1 := by
    simp only [IpSpec.Machine.emit, hm0, List.length_append, List.length_singleton, rowsM]
  by_cases full : n ≥ Q
  · -- The upper queue is full.
    refine ⟨false, s, payload, ?_, rfl, HandlesStep.refl s, enc, ?_⟩
    · unfold send.Ip.refuse_first
      simp only [hn, bind_ok, full, ↓reduceIte]
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨trivial, fun fit => ?_⟩
      have row := fit.2.1
      have nq : Q.val ≤ n.val := (UScalar.le_equiv _ _).mp full
      rw [emitRows] at row
      simp only [conf] at row
      omega
  have open_row : n.val < Q.val := by
    have : ¬ Q.val ≤ n.val := fun h => full ((UScalar.le_equiv _ _).mpr h)
    omega
  -- The request, the freed charge and the refusal's charge.
  have get0 : fictionet_core.deque.Deque.get s.icmp 0#usize = ok (some o) := by
    rw [DequeProofs.get_spec s.icmp (o :: xs) holds]; rfl
  have firstReq : send.Ip.first_request inst s = ok (some r) := by
    unfold send.Ip.first_request
    simp only [get0, bind_ok, hr]
  obtain ⟨c, hc, hcv⟩ := outgoing_charge bytes inst.coreconvertAsRefSelfSliceU8Inst o oin.1
    oin.2.1 small
  obtain ⟨freed, hf, hfv⟩ := add_ok 1#u64 c (by
    rw [show (1#u64).val = 1 from rfl, hcv]
    omega)
  have firstCharge : send.Ip.first_charge inst s = ok freed := by
    unfold send.Ip.first_charge
    simp only [get0, bind_ok, hc, hf]
  have freedv : freed.val = 1 + (outgoing bytes o).storage := by
    rw [hfv, show (1#u64).val = 1 from rfl, hcv, ost]
  obtain ⟨i1, hi1, hi1v⟩ := output_charge bytes laws (.Refused r) rin (by
    rw [outR, refusedStorage, ost]; omega)
  rw [outR, refusedStorage] at hi1v
  obtain ⟨charge, hch, hchv⟩ := add_ok 1#u64 i1 (by
    rw [show (1#u64).val = 1 from rfl, hi1v, ost]
    omega)
  have chargev : charge.val = 1 + ((outgoing bytes o).storage + 8) := by
    rw [hchv, hi1v]; rfl
  have freedLe : freed.val ≤ s.storage.val := by rw [freedv, ← mst, st0]; omega
  have fa := fits_after_spec inst s charge freed freedLe budget
  have run0 : send.Ip.refuse_first inst s = (do
      let b ← reassembly.Ip.fits_after inst s charge freed
      if b then
        let (_, d) ← fictionet_core.deque.Deque.pop_front s.icmp
        let self1 ← engine.Ip.release_storage inst { s with icmp := d } freed
        let (_, self2) ← engine.Ip.hand_up inst self1 (engine.Output.Refused r)
        let i2 ← self2.storage + charge
        ok (true, { self2 with storage := i2 })
      else ok (false, s)) := by
    unfold send.Ip.refuse_first
    simp only [hn, bind_ok, full, ↓reduceIte, firstReq, firstCharge, hi1, hch]
  rw [run0, fa, bind_ok]
  have emitStorage : (m0.emit (.refused ((outgoing bytes o).request payload))).storage =
      s.storage.val - freed.val + charge.val := by
    rw [stE, freedv, chargev, ← mst, st0]
    omega
  by_cases fits : s.storage.val - freed.val + charge.val ≤ s.config.state_budget.val
  · rw [decide_eq_true fits]
    simp only [↓reduceIte]
    obtain ⟨d', hpop, hd'⟩ := DequeProofs.pop_front_spec s.icmp (o :: xs) holds
    obtain ⟨v, hv, hvv⟩ := release_spec inst { s with icmp := d' } freed freedLe
    replace hvv : v.val = s.storage.val - freed.val := hvv
    obtain ⟨res, s2, push, cases⟩ :=
      hand_up_spec bytes inst { s with icmp := d', storage := v } rxs rheld (.Refused r)
    rcases cases with ⟨_, rfl, ⟨q', q'', rfl⟩, held'⟩ | ⟨long, -, -⟩
    swap; · omega
    obtain ⟨total, ht, htv⟩ := add_ok v charge (by
      have hb : s.config.state_budget.val < 2 ^ 64 := by scalar_tac
      rw [hvv]; omega)
    refine ⟨true, { s with icmp := d', storage := total, received := q', outputs := q'' }, payload,
      ?_, rfl, HandlesStep.of_same rfl rfl rfl rfl, enc, ?_⟩
    · simp [hpop, hv, push, ht]
    simp only [↓reduceIte]
    have storageEq : (m0.emit (.refused ((outgoing bytes o).request payload))).storage =
        total.val := by
      rw [emitStorage, htv, hvv]
    have fit : (m0.emit (.refused ((outgoing bytes o).request payload))).Fits
        (conf s.config Q S F H) := by
      obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10⟩ := rel.fits
      refine ⟨by rw [emitStorage]; simp only [conf]; omega, ?_, f3, ?_, f5, f6, f7, f8, f9, f10⟩
      · rw [emitRows]; simp only [conf]; omega
      · simp only [IpSpec.Machine.emit, hm0, List.length_map]
        rw [hm', List.length_cons, List.length_map] at f4
        omega
    refine ⟨fit, ?_⟩
    exact
      { now := rel.now, ttl := rel.ttl, hopLimit := rel.hopLimit
        errorCredit := rel.errorCredit, errorSendCredit := rel.errorSendCredit
        sizes := rel.sizes
        received := ⟨rxs ++ [.Refused r],
            Upper.of_fields bytes _ held' rfl rfl rfl rfl rfl rfl rfl rfl rfl, by
            simp [IpSpec.Machine.emit, hm0, hm, outR], by
            intro x hx
            rcases List.mem_append.mp hx with hx | hx
            · exact hin x hx
            · rw [List.mem_singleton.mp hx]; exact rin, by
            intro x hx
            rcases List.mem_append.mp hx with hx | hx
            · exact hfresh x hx
            · rw [List.mem_singleton.mp hx]; trivial⟩
        transmitted := rel.transmitted
        icmp := ⟨xs, hd', rfl, fun x hx => iin x (List.mem_cons_of_mem _ hx)⟩
        delivered := rel.delivered
        slots := rel.slots, recent := rel.recent, sent := rel.sent, paths := rel.paths
        routes := rel.routes, failed := rel.failed, controls := rel.controls
        errors := rel.errors, storage := storageEq, fits := fit, distinct := rel.distinct
        oneRoute := rel.oneRoute, onePath := rel.onePath, pathFamily := rel.pathFamily
        routeFamily := rel.routeFamily, oneFailed := rel.oneFailed
        freshSlots := rel.freshSlots, zeroHeaders := rel.zeroHeaders, valid := rel.valid
        ids := rel.ids, issued := rel.issued }
  · rw [decide_eq_false fits]
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨false, s, payload, rfl, rfl, HandlesStep.refl s, enc, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨trivial, fun fit => fits ?_⟩
    have b := fit.1
    rw [emitStorage] at b
    simpa only [conf] using b

end Refuse

end IpRust

namespace IpSpec

/-- With no next hop for the head of the ICMP queue, every admitted
`emitIcmp` hands it up refused, with some encoding as the request's payload
(`Transition.emitIcmpNoRoute`); an upper message is never congested. -/
theorem admitted_no_route {cfg : Config} {m m' : Machine} {o : IcmpOutgoing}
    {rest : List IcmpOutgoing} (head : m.icmpTransmitted = o :: rest)
    (missing : ¬ ∃ hop routes, IcmpRoute cfg m o hop routes)
    (h : Admitted cfg m .emitIcmp m') :
    ∃ payload, IcmpEncoded o payload ∧
      m' = { m with icmpTransmitted := rest }.emit (.refused (o.request payload)) ∧
      m'.Fits cfg := by
  cases h with
  | accept t room =>
    cases t with
    | emitIcmp4 o2 rest2 _ _ hop rs head2 _ _ _ _ _ route =>
      rw [head] at head2
      cases head2
      exact absurd ⟨hop, rs, route⟩ missing
    | emitIcmp4Fragments o2 rest2 _ _ _ hop rs head2 _ _ _ _ _ route =>
      rw [head] at head2
      cases head2
      exact absurd ⟨hop, rs, route⟩ missing
    | emitIcmp6 o2 rest2 _ _ hop rs head2 _ _ _ _ _ route =>
      rw [head] at head2
      cases head2
      exact absurd ⟨hop, rs, route⟩ missing
    | emitIcmp6Fragments o2 rest2 _ _ _ hop rs head2 _ _ _ _ _ _ _ route =>
      rw [head] at head2
      cases head2
      exact absurd ⟨hop, rs, route⟩ missing
    | emitIcmpTooMany o2 rest2 _ hop rs head2 _ _ _ route =>
      rw [head] at head2
      cases head2
      exact absurd ⟨hop, rs, route⟩ missing
    | emitIcmpTooLarge o2 rest2 _ hop rs head2 _ _ _ route =>
      rw [head] at head2
      cases head2
      exact absurd ⟨hop, rs, route⟩ missing
    | emitIcmpNoRoute o2 rest2 payload head2 encoded _ =>
      rw [head] at head2
      cases head2
      exact ⟨payload, encoded, rfl, room⟩
  | congested lower => exact lower.elim

/-- From an empty ICMP queue no `emitIcmp` is admitted: every transition
takes the head. -/
theorem admitted_empty {cfg : Config} {m m' : Machine} (empty : m.icmpTransmitted = [])
    (h : Admitted cfg m .emitIcmp m') : False := by
  cases h with
  | accept t _ =>
    cases t with
    | emitIcmp4 o2 rest2 _ _ hop rs head2 => rw [empty] at head2; cases head2
    | emitIcmp4Fragments o2 rest2 _ _ _ hop rs head2 => rw [empty] at head2; cases head2
    | emitIcmp6 o2 rest2 _ _ hop rs head2 => rw [empty] at head2; cases head2
    | emitIcmp6Fragments o2 rest2 _ _ _ hop rs head2 => rw [empty] at head2; cases head2
    | emitIcmpNoRoute o2 rest2 payload head2 => rw [empty] at head2; cases head2
    | emitIcmpTooMany o2 rest2 _ hop rs head2 => rw [empty] at head2; cases head2
    | emitIcmpTooLarge o2 rest2 _ hop rs head2 => rw [empty] at head2; cases head2
  | congested lower => exact lower.elim

end IpSpec

namespace IpRust

section Arms

variable {B : Type} (bytes : B → List U8)

/-- `emit_icmp` with nothing waiting: nothing happens, and the spec admits
nothing. -/
theorem emit_icmp_empty {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    (holds : DequeProofs.Holds s.icmp []) :
    send.Ip.emit_icmp inst s = ok (false, s) ∧ UpperStep bytes s m .emitIcmp false s := by
  obtain ⟨ixs, iheld, him, -⟩ := rel.icmp
  have same := DequeProofs.holds_unique s.icmp ixs [] iheld holds
  subst same
  refine ⟨?_, rfl, HandlesStep.refl s, ?_⟩
  · unfold send.Ip.emit_icmp send.Ip.first_routable
    rw [DequeProofs.get_spec s.icmp [] holds]
    simp
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨trivial, fun ⟨m', a⟩ => IpSpec.admitted_empty (by rw [him]; rfl) a⟩

/-- The head `o` of the queue in the related spec state. -/
theorem head_view {Q S F H : Usize} {s : engine.Ip B Q S F H} {m : IpSpec.Machine}
    (rel : Rel bytes s m) {o : engine.IcmpOutgoing B} {xs : List (engine.IcmpOutgoing B)}
    (holds : DequeProofs.Holds s.icmp (o :: xs)) :
    m.icmpTransmitted = outgoing bytes o :: xs.map (outgoing bytes) ∧ OutgoingIn bytes o := by
  obtain ⟨ixs, iheld, him, iin⟩ := rel.icmp
  have same := DequeProofs.holds_unique s.icmp ixs (o :: xs) iheld holds
  subst same
  exact ⟨by rw [him, List.map_cons], iin o (by simp)⟩

/-- `emit_icmp` when the oldest message has no next hop
(`Transition.emitIcmpNoRoute`), two-sided: it goes back up refused, as the
request whose payload is its one encoding, when the result fits; otherwise
the engine is unchanged and the spec admits nothing. Under `Rel`,
`BufferLaws` and `Kept` (its `icmpOptions4` field gives the head's `OptionsOk`). -/
theorem emit_icmp_no_route {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    {draft : Draft → List U8} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    (o : engine.IcmpOutgoing B) (xs : List (engine.IcmpOutgoing B))
    (holds : DequeProofs.Holds s.icmp (o :: xs)) (kept : IpSpec.Kept (conf s.config Q S F H) m)
    (missing : ¬ ∃ hop routes,
      IpSpec.IcmpRoute (conf s.config Q S F H) m (outgoing bytes o) hop routes) :
    ∃ r s', send.Ip.emit_icmp inst s = ok (r, s') ∧ UpperStep bytes s m .emitIcmp r s' := by
  obtain ⟨head, oin⟩ := head_view bytes rel holds
  have optOk : OptionsOk (outgoing bytes o) := Kept.optionsOk kept (by rw [head]; simp)
  obtain ⟨b, hb, biff⟩ := icmp_routable_spec bytes inst laws s m rel o oin optOk
  have bf : b = false := by
    cases b
    · rfl
    · exact absurd (biff.mp rfl) missing
  subst bf
  have get0 : fictionet_core.deque.Deque.get s.icmp 0#usize = ok (some o) := by
    rw [DequeProofs.get_spec s.icmp (o :: xs) holds]; rfl
  have run : send.Ip.emit_icmp inst s = send.Ip.refuse_first inst s := by
    unfold send.Ip.emit_icmp send.Ip.first_routable
    simp only [get0, bind_ok, hb, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨r, s', payload, hr, cfgEq, handles, enc, cases⟩ :=
    refuse_first_spec bytes inst laws s m rel o xs holds optOk.1
  refine ⟨r, s', by rw [run, hr], cfgEq, handles, ?_⟩
  cases r
  · simp only [Bool.false_eq_true, ↓reduceIte] at cases ⊢
    obtain ⟨same, nofit⟩ := cases
    refine ⟨same, fun ⟨m', a⟩ => ?_⟩
    obtain ⟨p, enc', eq, fit⟩ := IpSpec.admitted_no_route head missing a
    have pe := IpSpec.Interface.icmpEncoded_unique (outgoing_queued bytes o oin) enc' enc
    subst pe eq
    exact nofit fit
  · simp only [↓reduceIte] at cases ⊢
    obtain ⟨fit, rel'⟩ := cases
    exact ⟨_, .accept (.emitIcmpNoRoute m _ _ payload head enc missing) fit, rel'⟩

end Arms

/-! ## The frame of an ICMP message: the header, the ICMP header, the data -/

section Frame

variable {B : Type} (bytes : B → List U8)

/-- The copy loop of `frame_of`: positions `length + j` for `k ≤ j < 8`
take the ICMP header's octets, the others stay. -/
theorem frame_of_loop_spec (header : Array U8 8#usize) (length : Usize)
    (hl : length.val + 8 ≤ 72) :
    ∀ n (k : Usize) (out : Array U8 72#usize), 8 - k.val = n → k.val ≤ 8 →
      ∃ a, send.frame_of_loop out length header k = ok a ∧
        ∀ j, a.val[j]? = if length.val + k.val ≤ j ∧ j < length.val + 8 then
          header.val[j - length.val]? else out.val[j]? := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro k out hn kle
    unfold send.frame_of_loop
    by_cases go : k < 8#usize
    · rw [ite_yes go]
      have kv : k.val < 8 := by have := (UScalar.lt_equiv _ _).mp go; simpa using this
      obtain ⟨v, hv, hvv⟩ := ok_of_spec (Array.index_usize_spec header k (by scalar_tac))
      obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (Usize.add_spec (x := length) (y := k)
        (by scalar_tac))
      have i1v : i1.val = length.val + k.val := by scalar_tac
      obtain ⟨a, ha, hav⟩ := ok_of_spec (Array.update_spec out i1 v (by scalar_tac))
      obtain ⟨next, hnext, hnextv⟩ := ok_of_spec (Usize.add_spec
        (x := k) (y := 1#usize) (by scalar_tac))
      have nv : next.val = k.val + 1 := by scalar_tac
      rw [hv, bind_ok, hi1, bind_ok, ha, bind_ok, hnext, bind_ok]
      obtain ⟨r, hr, hrv⟩ := ih (8 - next.val) (by omega) next a rfl (by omega)
      refine ⟨r, hr, fun j => ?_⟩
      rw [hrv j, nv, hav, Array.set_val_eq]
      by_cases eq : j = length.val + k.val
      · subst j
        have al : out.val.length = 72 := by simp
        have hl8 : header.val.length = 8 := by simp
        rw [ite_no (by omega), ite_yes ⟨le_rfl, by omega⟩, i1v,
          List.getElem?_set_self (by omega), hvv, Nat.add_sub_cancel_left,
          List.getElem?_eq_getElem (by omega)]
      · rw [List.getElem?_set_ne (by rw [i1v]; omega)]
        by_cases inside : length.val + (k.val + 1) ≤ j ∧ j < length.val + 8
        · rw [ite_yes inside, ite_yes ⟨by omega, inside.2⟩]
        · rw [ite_no inside, ite_no (fun c => inside ⟨by omega, c.2⟩)]
    · rw [ite_no go]
      have stop : k.val = 8 := by
        have := mt (UScalar.lt_equiv k 8#usize).mpr go
        simp at this
        omega
      refine ⟨out, rfl, fun j => ?_⟩
      rw [ite_no (by omega)]

/-- The first `e + 8` octets after the loop: the first `e` as they were,
then the ICMP header. -/
theorem frame_take (out a : Array U8 72#usize) (header : Array U8 8#usize) (e : Nat)
    (he : e + 8 ≤ 72)
    (get : ∀ j, a.val[j]? = if e + 0 ≤ j ∧ j < e + 8 then header.val[j - e]? else out.val[j]?) :
    octets (a.val.take (e + 8)) = (octets out.val).take e ++ octets header.val := by
  apply List.ext_getElem?
  intro j
  simp only [octets, List.map_take, List.getElem?_take, List.getElem?_map]
  have ol : out.val.length = 72 := by simp
  have hl : header.val.length = 8 := by simp
  by_cases je : j < e
  · rw [ite_yes (by omega), get j, ite_no (by omega), List.getElem?_append_left
      (by simp [ol]; omega), List.getElem?_take, ite_yes je, List.getElem?_map]
  · rw [List.getElem?_append_right (by simp [ol]; omega)]
    simp only [List.length_take, List.length_map, ol, List.getElem?_map]
    rw [show min e 72 = e by omega]
    by_cases j8 : j < e + 8
    · rw [ite_yes j8, get j, ite_yes ⟨by omega, j8⟩]
    · rw [ite_no j8, List.getElem?_eq_none (by rw [hl]; omega)]
      rfl

/-- `frame_of` for an IPv4 head with the ICMP header `h`: the frame for
`next` holds the datagram `Emits4` asks for of a request whose payload is
the ICMP header and the body, with the head's Identification. -/
theorem frame_of4_icmp_spec (inst : core.convert.AsRef B (Slice U8)) (next : fictionet_core.net.header.Address)
    (h : send.Head) (body : types.Held B) (hb : HeldIn bytes body) (hdr : Array U8 8#usize)
    (now : U64) (src dst : U32) (hs : h.source = .V4 src) (hd : h.destination = .V4 dst)
    (len40 : h.options_len.val ≤ 40)
    (m : IpSpec.Machine) (req : IpSpec.Send) (hnow : m.now = now.val)
    (rs : req.source = a4 src) (rd : req.destination = a4 dst)
    (rtos : req.tos = h.tos.val) (rproto : req.protocol = h.protocol.val)
    (rdf : req.dontFragment = h.dont_fragment)
    (rttl : req.hopLimit.getD m.ttl = h.hop_limit.val)
    (ropt : req.options = octets (h.options.val.take h.options_len.val))
    (sender : ∀ e, ¬ FictionetSpec.Ip.Ipv4OptionsError (IpSpec.paddedOptions4 req) e true)
    (hbody : req.payload = octets hdr.val ++ held bytes body)
    (total : 20 + 4 * ((req.options.length + 3) / 4) + req.payload.length ≤ 65535) :
    ∃ fr, send.frame_of inst next h body (some hdr) now = ok fr ∧ FrameIn bytes fr ∧
      fr.next_hop = next ∧ IpSpec.Emits4 m req (frameBytes bytes fr) ∧
      FictionetSpec.Ip.v4Identification (frameBytes bytes fr) = h.id.val := by
  obtain ⟨n, hn, hnv⟩ := held_len bytes inst body hb
  have hdl : (octets hdr.val).length = 8 := by simp [octets, hdr.property]
  have plen : req.payload.length = 8 + n.val := by
    rw [hbody, List.length_append, hdl, hnv]
  have hc : (UScalar.cast .Usize n).val = n.val := cast_usize_small n (by omega)
  obtain ⟨blen, hbl, hblv⟩ := ok_of_spec (Usize.add_spec (x := 8#usize)
    (y := UScalar.cast .Usize n) (by rw [hc]; scalar_tac))
  have blenv : blen.val = req.payload.length := by rw [hblv, hc, plen]; simp
  obtain ⟨e, a1, hw, ev, emits, ident⟩ := write_head4_spec (Array.repeat 72#usize 0#u8) h blen
    now src dst hs hd len40 m req hnow rs rd rtos rproto rdf rttl ropt sender
    blenv.symm (by rw [blenv]; exact total)
  have ol : req.options.length ≤ 40 := by
    rw [ropt]; simp only [octets, List.length_map, List.length_take]; omega
  have e60 : e.val ≤ 60 := by omega
  obtain ⟨a2, ha2, ha2v⟩ := frame_of_loop_spec hdr e (by omega) _ 0#usize a1 rfl (by simp)
  obtain ⟨i3, hi3, hi3v⟩ := ok_of_spec (Usize.add_spec (x := e) (y := 8#usize) (by scalar_tac))
  have i3v : i3.val = e.val + 8 := by rw [hi3v]; simp
  have i4v : (UScalar.cast .U8 i3).val = e.val + 8 := by rw [cast_u8_small i3 (by omega), i3v]
  have fbytes : frameBytes bytes (engine.Frame.mk next a2 (UScalar.cast .U8 i3) body) =
      (octets a1.val).take e.val ++ req.payload := by
    show octets (a2.val.take (UScalar.cast .U8 i3).val) ++ held bytes body = _
    rw [i4v, frame_take a1 a2 hdr e.val (by omega) ha2v, hbody, List.append_assoc]
  refine ⟨engine.Frame.mk next a2 (UScalar.cast .U8 i3) body, ?_,
    ⟨by rw [i4v]; omega, hb⟩, rfl, by rw [fbytes]; exact emits,
    by rw [fbytes]; exact ident⟩
  simp [send.frame_of, hn, lift, hbl, hw, ha2, hi3]

end Frame

/-! ## A whole IPv4 message: `transmit` with the ICMP header -/

section Whole

variable {B : Type} (bytes : B → List U8)

/-- The engine with the head of the ICMP queue taken out and its charge
released is related to the spec state with the head taken out. -/
theorem pop_rel {Q S F H : Usize} {s : engine.Ip B Q S F H} {m : IpSpec.Machine}
    (rel : Rel bytes s m) {o : engine.IcmpOutgoing B} {xs : List (engine.IcmpOutgoing B)}
    (holds : DequeProofs.Holds s.icmp (o :: xs))
    (q : fictionet_core.deque.Deque (engine.IcmpOutgoing B) Q) (hq : DequeProofs.Holds q xs)
    (w : U64) (hw : w.val = s.storage.val - (1 + (outgoing bytes o).storage)) :
    Rel bytes { s with icmp := q, storage := w }
      { m with icmpTransmitted := xs.map (outgoing bytes) } := by
  obtain ⟨head, -⟩ := head_view bytes rel holds
  obtain ⟨ixs, iheld, him, iin⟩ := rel.icmp
  have same := DequeProofs.holds_unique s.icmp ixs (o :: xs) iheld holds
  subst same
  have st0 := storage_pop m (outgoing bytes o) (xs.map (outgoing bytes)) head
  have mst : m.storage = s.storage.val := rel.storage
  have storageEq : ({ m with icmpTransmitted := xs.map (outgoing bytes) } : IpSpec.Machine).storage =
      w.val := by
    rw [hw, ← mst, st0]; omega
  have fit : ({ m with icmpTransmitted := xs.map (outgoing bytes) } : IpSpec.Machine).Fits
      (conf s.config Q S F H) := by
    obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10⟩ := rel.fits
    refine ⟨by rw [storageEq, hw]; rw [mst] at f1; omega, f2, f3, ?_, f5, f6, f7, f8, f9, f10⟩
    show (xs.map (outgoing bytes)).length ≤ _
    rw [head, List.length_cons] at f4
    omega
  exact
    { now := rel.now, ttl := rel.ttl, hopLimit := rel.hopLimit
      errorCredit := rel.errorCredit, errorSendCredit := rel.errorSendCredit
      sizes := rel.sizes, received := rel.received, transmitted := rel.transmitted
      icmp := ⟨xs, hq, rfl, fun x hx => iin x (List.mem_cons_of_mem _ hx)⟩
      delivered := rel.delivered, slots := rel.slots, recent := rel.recent, sent := rel.sent
      paths := rel.paths, routes := rel.routes, failed := rel.failed, controls := rel.controls
      errors := rel.errors, storage := storageEq, fits := fit, distinct := rel.distinct
      oneRoute := rel.oneRoute, onePath := rel.onePath, pathFamily := rel.pathFamily
      routeFamily := rel.routeFamily, oneFailed := rel.oneFailed
      freshSlots := rel.freshSlots, zeroHeaders := rel.zeroHeaders, valid := rel.valid
      ids := rel.ids, issued := rel.issued }

set_option maxHeartbeats 4000000 in
/-- `transmit` for a whole IPv4 ICMP message `o`, the head of the queue:
the ICMP header `hdr` and the message's data go out after the IPv4 header,
and the message's charge `freed` is released in the same step. Taken, the
spec's `emitIcmp4` successor (`Machine.sent4` from the state with the head
taken out) through the engine's next hop fits and, once the head is popped,
is related to the engine; the stream has moved on by the Identification's
draws. Refused, the engine is unchanged and no successor of any datagram
`Emits4` admits through any next hop fits. -/
theorem transmit4_icmp_spec {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    {draft : Draft → List U8} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    (o : engine.IcmpOutgoing B) (xs : List (engine.IcmpOutgoing B))
    (holds : DequeProofs.Holds s.icmp (o :: xs))
    (h : send.Head) (body : types.Held B) (hb : HeldIn bytes body) (hdr : Array U8 8#usize)
    (src dst : U32) (hs : h.source = .V4 src) (hd : h.destination = .V4 dst)
    (len40 : h.options_len.val ≤ 40)
    (req : IpSpec.Send) (rs : req.source = a4 src) (rd : req.destination = a4 dst)
    (rtos : req.tos = h.tos.val) (rproto : req.protocol = h.protocol.val)
    (rdf : req.dontFragment = h.dont_fragment) (df : h.dont_fragment = false)
    (rttl : req.hopLimit.getD m.ttl = h.hop_limit.val)
    (ropt : req.options = octets (h.options.val.take h.options_len.val))
    (sender : ∀ e, ¬ FictionetSpec.Ip.Ipv4OptionsError (IpSpec.paddedOptions4 req) e true)
    (hbody : req.payload = octets hdr.val ++ held bytes body)
    (total : 20 + 4 * ((req.options.length + 3) / 4) + req.payload.length ≤ 65535)
    (freed : U64) (hfreed : freed.val = 1 + (outgoing bytes o).storage)
    (fresh : IpSpec.IdTaken m req h.id.val = false ∧
      (EntropyProofs.view s.ids).pos + 4 * h.draws.val ≤ EntropySpec.keystreamLength) :
    ∃ r s' P, send.Ip.transmit inst s h body (some hdr) freed = ok (r, s') ∧
      s'.config = s.config ∧ HandlesStep s s' ∧ s'.icmp = s.icmp ∧
      (s'.delivered = s.delivered ∧ s'.delivered_chain = s.delivered_chain ∧
        s'.serials = s.serials ∧ s'.next_serial = s.next_serial) ∧ IpSpec.Emits4 m req P ∧
      FictionetSpec.Ip.v4Identification P = h.id.val ∧
      if r = true then
        ∃ hop routes, IpSpec.NextHop (conf s.config Q S F H) m false req.source req.destination
            req.tos hop routes ∧
          (({ m with icmpTransmitted := xs.map (outgoing bytes) } : IpSpec.Machine).sent4
            (conf s.config Q S F H) req P hop routes).Fits (conf s.config Q S F H) ∧
          (∀ q, DequeProofs.Holds q xs → Rel bytes { s' with icmp := q }
            (({ m with icmpTransmitted := xs.map (outgoing bytes) } : IpSpec.Machine).sent4
              (conf s.config Q S F H) req P hop routes)) ∧
          EntropyProofs.view s'.ids = (EntropyProofs.view s.ids).skip (4 * h.draws.val)
      else s' = s ∧ ∀ P' hop routes, IpSpec.Emits4 m req P' →
        IpSpec.NextHop (conf s.config Q S F H) m false req.source req.destination req.tos
          hop routes →
        ¬ (({ m with icmpTransmitted := xs.map (outgoing bytes) } : IpSpec.Machine).sent4
          (conf s.config Q S F H) req P' hop routes).Fits (conf s.config Q S F H) := by
  set m0 : IpSpec.Machine := { m with icmpTransmitted := xs.map (outgoing bytes) } with hm0
  obtain ⟨head, oin⟩ := head_view bytes rel holds
  have st0 : m.storage = m0.storage + (1 + (outgoing bytes o).storage) :=
    storage_pop m (outgoing bytes o) (xs.map (outgoing bytes)) head
  have mst : m.storage = s.storage.val := rel.storage
  have frameFor := fun next => frame_of4_icmp_spec bytes inst.coreconvertAsRefSelfSliceU8Inst next
    h body hb hdr s.now src dst hs hd len40 m req rel.now rs rd rtos rproto rdf rttl ropt sender
    hbody total
  obtain ⟨fr0, -, -, -, emits0, ident0⟩ := frameFor h.destination
  -- The refusal for any datagram, from the refusal for one.
  have d4 : req.destination.length = 4 := by rw [rd]; simp [a4, FictionetSpec.Ip.natBytes]
  have defaults : ∀ g ∈ IpSpec.gateways (conf s.config Q S F H) false, g.length = 4 := by
    intro g mem
    rw [← gatewayList_addr s.config Q S F H] at mem
    obtain ⟨a, am, rfl⟩ := List.mem_map.mp mem
    rw [length_addr, gatewayList_family s.config false a am]; rfl
  have emits0' : ∀ P, IpSpec.Emits4 m req P → IpSpec.Emits4 m0 req P := fun P e => e
  have nh0 : ∀ hop rs, IpSpec.NextHop (conf s.config Q S F H) m false req.source
      req.destination req.tos hop rs → IpSpec.NextHop (conf s.config Q S F H) m0 false req.source
      req.destination req.tos hop rs := fun hop rs n => by
    cases n with
    | direct here => exact .direct here
    | cached _ c found => exact .cached _ c found
    | default _ c a u => exact .default _ c a u
  have every : ∀ P hop routes, IpSpec.Emits4 m req P →
      IpSpec.NextHop (conf s.config Q S F H) m false req.source req.destination req.tos hop
        routes →
      ¬ (m0.sent4 (conf s.config Q S F H) req P hop routes).Fits (conf s.config Q S F H) →
      ∀ P' hop' routes', IpSpec.Emits4 m req P' →
        IpSpec.NextHop (conf s.config Q S F H) m false req.source req.destination req.tos
          hop' routes' →
        ¬ (m0.sent4 (conf s.config Q S F H) req P' hop' routes').Fits (conf s.config Q S F H) :=
    fun P hop routes e nh no P' hop' routes' e' nh' fits' =>
      no ((IpSpec.sent4_fits_iff (s := m0) d4 rel.routeFamily defaults (emits0' P e) (emits0' P' e')
        (nh0 _ _ nh) (nh0 _ _ nh')).mpr fits')
  -- The next hop.
  obtain ⟨on, ho, hop⟩ := next_hop_spec bytes inst s m rel h.source h.destination h.tos
    (by rw [hs, hd]; rfl)
  have src' : addr h.source = req.source := by rw [hs, rs]; rfl
  have dst' : addr h.destination = req.destination := by rw [hd, rd]; rfl
  have v6 : isV6 h.destination = false := by rw [hd]; rfl
  rw [src', dst', v6, ← rtos] at hop
  rcases on with _ | ⟨next, added⟩
  · refine ⟨false, s, _, by unfold send.Ip.transmit; rw [ho, bind_ok], rfl, HandlesStep.refl s,
      rfl, ⟨rfl, rfl, rfl, rfl⟩, emits0, ident0, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨trivial, fun _ _ _ _ nh => (hop (routable_of_nextHop nh)).elim⟩
  obtain ⟨nh, nfam, nadd⟩ := hop
  have nlen : (addr next).length = 4 := by rw [length_addr, nfam]; rfl
  -- The frame.
  obtain ⟨fr, hfr, fin, fnext, emits, ident⟩ := frameFor next
  generalize hP : frameBytes bytes fr = P at emits ident
  have fview : frame bytes fr = ⟨addr next, P⟩ := by
    show (⟨addr fr.next_hop, frameBytes bytes fr⟩ : IpSpec.Frame) = _
    rw [fnext, hP]
  have plen : P.length = 20 + 4 * ((req.options.length + 3) / 4) + req.payload.length := by
    have := emits.1; omega
  obtain ⟨n6, hn6, hn6v⟩ := frame_charge bytes inst.coreconvertAsRefSelfSliceU8Inst fr fin
    (by rw [fview]; show (addr next).length + P.length < 2 ^ 64; rw [nlen, plen]; omega)
  have n6v : n6.val = 4 + P.length := by
    rw [hn6v, fview]; show (addr next).length + P.length = _; rw [nlen]
  -- The Identification the datagram takes.
  have dfP : FictionetSpec.Ip.v4DF P = h.dont_fragment := by rw [emits.2.2.2.2.2.1, rdf]
  let kk : Option engine.Key := some (.V4 src dst h.protocol h.id)
  have hkey : send.taken_key h = ok kk := by
    rw [taken_key_spec]; simp [hs, hd, df, kk]
  obtain ⟨kc, hkc, hkcv⟩ := key_charge_spec kk
  have remembered : IpSpec.remember (conf s.config Q S F H) m0 req P =
      m0.recent ++ (kk.map (fun k => (key k, m0.now + (conf s.config Q S F H).mdl))).toList := by
    unfold IpSpec.remember
    rw [dfP, df]
    simp only [Bool.false_eq_true, ↓reduceIte, kk, Option.map_some, Option.toList_some, key, rs,
      rd, rproto, ident]
  have recCost : IpSpec.storageList (fun e => e.1.storage)
      (IpSpec.remember (conf s.config Q S F H) m0 req P) =
      IpSpec.storageList (fun e => e.1.storage) m0.recent + kc.val := by
    rw [remembered, hkcv]
    simp [kk, IpSpec.storageList_append_one]
  -- What the history keeps and frees.
  obtain ⟨kept, hk, hkv⟩ : ∃ kept : U64,
      (if s.config.discover4 = true then
        send.kept_charge inst.coreconvertAsRefSelfSliceU8Inst fr false else ok 0#u64) = ok kept ∧
      kept.val = if s.config.discover4 = true then
        1 + ((frameBytes bytes fr).take (IpSpec.quoteRoom false)).length else 0 := by
    by_cases d : s.config.discover4 = true
    · obtain ⟨c, hc, hcv⟩ := kept_charge_spec bytes inst.coreconvertAsRefSelfSliceU8Inst fr fin
        false
      exact ⟨c, by simp only [d, ↓reduceIte, hc], by simp only [d, ↓reduceIte, hcv]⟩
    · exact ⟨0#u64, by simp only [d, Bool.false_eq_true, ↓reduceIte],
        by simp only [d, Bool.false_eq_true, ↓reduceIte]; rfl⟩
  have keptSmall : kept.val ≤ 549 := by
    rw [hkv]; split
    · simp only [List.length_take, IpSpec.quoteRoom, Bool.false_eq_true, ↓reduceIte]; omega
    · omega
  obtain ⟨ys, hys, hmys, -, -, -⟩ := rel.sent
  obtain ⟨ys', hys', -, c, hc, hcv⟩ := oldest_sent_charge_spec bytes inst s m rel
  have same := DequeProofs.holds_unique s.sent ys ys' hys hys'
  subst same
  replace hcv : c.val = (ys.head?.map (fun q => 1 + (sentBytes bytes q).length)).getD 0 := by
    rw [hcv]; clear hys hmys hys'; cases ys <;> rfl
  obtain ⟨i5, hi5, hi5v⟩ := DequeProofs.len_spec s.sent ys hys
  obtain ⟨evc, hevc, hevcv⟩ : ∃ evc : U64,
      (if (s.config.discover4 && decide (i5 ≥ H)) = true then send.Ip.oldest_sent_charge inst s
        else ok 0#u64) = ok evc ∧
      evc.val = if s.config.discover4 = true ∧ H.val ≤ ys.length then
        ((ys.head?.map (fun q => 1 + (sentBytes bytes q).length)).getD 0) else 0 := by
    by_cases d : s.config.discover4 = true ∧ H.val ≤ ys.length
    · have ge : i5 ≥ H := (UScalar.le_equiv _ _).mpr (by omega)
      exact ⟨c, by simp [d.1, ge, hc], by rw [ite_yes d, hcv]⟩
    · refine ⟨0#u64, ?_, by rw [ite_no d]; rfl⟩
      by_cases d4' : s.config.discover4 = true
      · have : ¬ i5 ≥ H := fun g => d ⟨d4', by have := (UScalar.le_equiv _ _).mp g; omega⟩
        simp [d4', this]
      · simp [d4']
  have sentStorage : IpSpec.storageList (fun x => x.bytes.length) m0.sent ≤ m0.storage :=
    sent_le_storage m0
  have evcle : evc.val ≤ m0.storage := by
    rw [hevcv]; split
    · cases ys with
      | nil => simp
      | cons q rest =>
        have e : m0.sent = m.sent := rfl
        rw [e, hmys, List.map_cons, IpSpec.storageList_cons] at sentStorage
        simp only [sentRow] at sentStorage
        simp only [List.head?_cons, Option.map_some, Option.getD_some]
        omega
    · omega
  obtain ⟨D, hist, hD, hcost⟩ := kept4_record bytes inst laws s m rel fr fin kept evc hkv
    (fun ys2 h2 => by rw [DequeProofs.holds_unique s.sent ys2 ys h2 hys]; exact hevcv)
  rw [hP] at hD hcost
  -- The charge.
  obtain ⟨rc, hrc, hrcv⟩ := route_charge_spec added
  have rcle : rc.val ≤ 33 := by
    rw [hrcv]; rcases added with _ | r
    · simp
    · simp only [Option.map_some, Option.getD_some, route, length_addr]
      split <;> split <;> omega
  have kcle : kc.val ≤ 9 := by
    rw [hkcv]; simp [kk, key, IpSpec.Key.storage, length_a4]
  have budget : s.config.state_budget.val < 2 ^ 64 := by scalar_tac
  have room0 : s.storage.val ≤ s.config.state_budget.val := rel.room
  obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (U64.add_spec (x := 1#u64) (y := n6) (by scalar_tac))
  obtain ⟨i3, hi3, hi3v⟩ := ok_of_spec (U64.add_spec (x := i2) (y := kept) (by scalar_tac))
  obtain ⟨i4, hi4, hi4v⟩ := ok_of_spec (U64.add_spec (x := i3) (y := rc) (by scalar_tac))
  obtain ⟨charge, hch, hchv⟩ := ok_of_spec (U64.add_spec (x := i4) (y := kc) (by scalar_tac))
  obtain ⟨rel0, hrel0, hrel0v⟩ := ok_of_spec (U64.add_spec (x := evc) (y := freed) (by
    have : evc.val + freed.val ≤ s.storage.val := by rw [hfreed, ← mst, st0]; omega
    scalar_tac))
  have rel0v : rel0.val = evc.val + freed.val := hrel0v
  have chv : charge.val = 1 + (4 + P.length) + kept.val + rc.val + kc.val := by
    have one : (1#u64 : U64).val = 1 := rfl
    rw [hchv, hi4v, hi3v, hi2v, n6v, one]
  -- The spec successor's storage.
  have routesCost : IpSpec.storageList (fun r => r.destination.length + r.gateway.length)
      (m0.routes ++ (added.map route).toList) =
      IpSpec.storageList (fun r => r.destination.length + r.gateway.length) m0.routes + rc.val := by
    rw [hrcv]; rcases added with _ | r
    · simp
    · simp [IpSpec.storageList_append_one]
  have st := IpSpec.sent4_storage_sum (conf s.config Q S F H) m0 req P (addr next)
    (m0.routes ++ (added.map route).toList)
  rw [recCost, routesCost, nlen] at st
  have hcost' : IpSpec.storageList (fun x => x.bytes.length)
      (m0.record (conf s.config Q S F H) false [P]) + evc.val =
      IpSpec.storageList (fun x => x.bytes.length) m0.sent + kept.val := hcost
  have stv : (m0.sent4 (conf s.config Q S F H) req P (addr next)
      (m0.routes ++ (added.map route).toList)).storage + rel0.val =
      s.storage.val + charge.val := by
    rw [rel0v, hfreed, chv, ← mst, st0]
    omega
  -- The room the engine checks is the room the successor needs.
  obtain ⟨txs, htx, hmtx, txin⟩ := rel.transmitted
  obtain ⟨rxs, ⟨hrx, hcx⟩, hmr, -, -⟩ := rel.recent
  obtain ⟨rows, hrows, hmrows⟩ := rel.routes
  have recLen : (IpSpec.remember (conf s.config Q S F H) m0 req P).length =
      m0.recent.length + 1 := by
    rw [remembered]; simp [kk]
  have bv : (conf s.config Q S F H).stateBudget = s.config.state_budget.val := rfl
  have fitsIff : (m0.sent4 (conf s.config Q S F H) req P (addr next)
      (m0.routes ++ (added.map route).toList)).Fits (conf s.config Q S F H) ↔
      (s.storage.val - rel0.val + charge.val ≤ s.config.state_budget.val ∧
        m.transmitted.length + (1#u64 : U64).val ≤ Q.val ∧
        (kk.isSome = true → m.recent.length < min H.val 65536) ∧
        (added.isSome = true → m.routes.length < H.val)) := by
    obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10⟩ := rel.fits
    have f4' : m0.icmpTransmitted.length ≤ (conf s.config Q S F H).outgoingRows := by
      show (xs.map (outgoing bytes)).length ≤ _
      rw [head, List.length_cons] at f4
      omega
    have le0 : rel0.val ≤ s.storage.val := by rw [rel0v, hfreed, ← mst, st0]; omega
    have r0l : m0.recent.length = m.recent.length := rfl
    have t0l : m0.routes.length = m.routes.length := rfl
    have x0l : m0.transmitted.length = m.transmitted.length := rfl
    constructor
    · rintro ⟨g1, -, g3, -, -, -, g7, -, g9, -⟩
      refine ⟨by rw [bv] at g1; omega, ?_, ?_, ?_⟩
      · simp only [IpSpec.Machine.sent4, List.length_append, List.length_singleton] at g3
        show _ + 1 ≤ _; exact g3
      · intro _
        simp only [IpSpec.Machine.sent4, recLen] at g7
        show _ < min H.val 65536; simp only [conf] at g7; omega
      · intro some
        simp only [IpSpec.Machine.sent4, List.length_append] at g9
        rcases added with _ | r
        · simp at some
        · simp only [Option.map_some, Option.toList_some, List.length_singleton, conf] at g9
          omega
    · rintro ⟨g1, g3, g7, g9⟩
      refine ⟨by rw [bv]; omega, f2, ?_, f4', f5, f6, ?_, f8, ?_, f10⟩
      · simp only [IpSpec.Machine.sent4, List.length_append, List.length_singleton]
        exact g3
      · simp only [IpSpec.Machine.sent4, recLen]
        have := g7 rfl; simp only [conf]; omega
      · simp only [IpSpec.Machine.sent4, List.length_append]
        rcases added with _ | r
        · simpa using f9
        · have := g9 rfl; simp only [Option.map_some, Option.toList_some, List.length_singleton,
            conf]; omega
  have hroom := room_for_spec bytes inst s m rel charge rel0 1#u64 kk.isSome added.isSome
    (by rw [rel0v, hfreed, ← mst, st0]; omega)
  by_cases room : s.storage.val - rel0.val + charge.val ≤ s.config.state_budget.val ∧
      m.transmitted.length + (1#u64 : U64).val ≤ Q.val ∧
      (kk.isSome = true → m.recent.length < min H.val 65536) ∧
      (added.isSome = true → m.routes.length < H.val)
  · -- Taken.
    have fitS := fitsIff.mpr room
    obtain ⟨r1, r2, r3, r4⟩ := room
    replace hroom : send.Ip.room_for inst s charge rel0 1#u64 kk.isSome added.isSome = ok true := by
      rw [hroom]; exact congrArg ok (decide_eq_true ⟨r1, r2, r3, r4⟩)
    obtain ⟨rts, hadd, hrts⟩ := add_route_spec inst s rows hrows added (fun sm => by
      have := r4 sm; rw [hmrows, List.length_map] at this; exact this)
    obtain ⟨rcq, uq, ids', htake, hrcq, hinv, hview⟩ := take_id_spec inst
      { s with routes := rts } rxs hrx hcx kk h.draws
      (fun sm => by have := r3 sm; rw [hmr, List.length_map] at this; omega) rel.ids.1
      (fun _ => fresh.2)
    obtain ⟨r0, qq, hpush, cases⟩ := QueueProofs.push_spec s.transmitted txs htx fr
    rcases cases with ⟨_, rfl, htq⟩ | ⟨ge, -, -⟩
    swap; · rw [hmtx, List.length_map] at r2; simp at r2; omega
    have le0 : rel0.val ≤ s.storage.val := by rw [rel0v, hfreed, ← mst, st0]; omega
    obtain ⟨v, hv, hvv⟩ := account_spec inst
      { s with routes := rts, recent := rcq, id_stamps := uq, ids := ids', sent := D, transmitted := qq } rel0 charge
      le0 r1
    replace hvv : v.val = s.storage.val - rel0.val + charge.val := hvv
    refine ⟨true, { s with routes := rts, recent := rcq, id_stamps := uq, ids := ids', sent := D,
                           transmitted := qq, storage := v },
      P, ?_, rfl, HandlesStep.of_same rfl rfl rfl rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩, emits, ident,
      ?_⟩
    · unfold send.Ip.transmit
      simp only [ho, bind_ok, is_v6_spec, v6, hfr, hkey, Bool.false_eq_true, ↓reduceIte, hk, hi5,
        hevc, hn6, hi2, hi3, hrc, hi4, hkc, hch, hrel0, is_some_eq, hroom, hadd, htake,
        hist { s with routes := rts, recent := rcq, id_stamps := uq, ids := ids' } rfl rfl, hpush]
      simp [hv]
    · simp only [↓reduceIte]
      refine ⟨addr next, m.routes ++ (added.map route).toList, nh, fitS, ?_, ?_⟩
      · intro q hq
        have wle : freed.val ≤ s.storage.val := by rw [hfreed, ← mst, st0]; omega
        obtain ⟨w, -, hwv⟩ := ok_of_spec (U64.sub_spec (x := s.storage) (y := freed) wle)
        have rel0' := pop_rel bytes rel holds q hq w (by rw [hwv.1, hfreed])
        rw [sent4_sentOne, ← fview]
        have tr := taken_rows bytes s m rel rxs hrx kk
        refine sent_rel bytes { s with icmp := q, storage := w } m0 rel0' false (frame bytes fr)
          (IpSpec.remember (conf s.config Q S F H) m0 req P) (m.routes ++ (added.map route).toList)
          rts rcq uq ids' D qq v
          ⟨rows ++ added.toList, hrts, by rw [hmrows, List.map_append]; rcases added <;> rfl⟩
          (nh.routes_nodup rel.oneRoute) (nh.routes_family rel.routeFamily defaults)
          ⟨_, hrcq, by rw [remembered]; exact tr.1, tr.2.1, tr.2.2⟩
          ⟨hinv, by rw [hview]; exact rel.ids.2⟩
          (by rw [fview]; exact hD)
          ⟨txs ++ [fr], htq, by
            show m.transmitted ++ [frame bytes fr] = _
            rw [hmtx, List.map_append, List.map_singleton], by
            intro f hf
            rcases List.mem_append.mp hf with hf | hf
            · exact txin f hf
            · rw [List.mem_singleton.mp hf]; exact fin⟩
          ?_ (by rw [fview, ← sent4_sentOne]; exact fitS)
        rw [fview, ← sent4_sentOne, hvv]
        show (m0.sent4 (conf s.config Q S F H) req P (addr next)
          (m0.routes ++ (added.map route).toList)).storage = s.storage.val - rel0.val + charge.val
        omega
      · rw [hview]; simp [kk]
  · -- Refused.
    replace hroom : send.Ip.room_for inst s charge rel0 1#u64 kk.isSome added.isSome = ok false := by
      rw [hroom]; exact congrArg ok (decide_eq_false room)
    refine ⟨false, s, P, ?_, rfl, HandlesStep.refl s, rfl, ⟨rfl, rfl, rfl, rfl⟩, emits, ident,
      ?_⟩
    · unfold send.Ip.transmit
      simp only [ho, bind_ok, is_v6_spec, v6, hfr, hkey, Bool.false_eq_true, ↓reduceIte, hk, hi5,
        hevc, hn6, hi2, hi3, hrc, hi4, hkc, hch, hrel0, is_some_eq, hroom]
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨trivial, every P _ _ emits nh (fun f => room (fitsIff.mp f))⟩

end Whole

end IpRust

namespace IpSpec

/-- The host's one fragment of a whole ICMP message has the successor of
`Machine.sentFragments4` from the state with the head taken out. -/
theorem request_protocol4 {o : IcmpOutgoing} (v4 : o.ipv6 = false) (payload : List UInt8) :
    (o.request payload).protocol = 1 := by
  simp [IcmpOutgoing.request, v4]

/-- With a next hop for the IPv4 head `o` of the ICMP queue and a message
that fits EMTU_S whole, every admitted `emitIcmp` sends the whole datagram
(`Transition.emitIcmp4`) or the host's one fragment of it
(`Transition.emitIcmp4Fragments` on RFC 791 3.2's plan, `plan4_one`), with
some encoding of the message as the payload. -/
theorem admitted_emit4_whole {cfg : Config} {m m' : Machine} {o : IcmpOutgoing}
    {rest : List IcmpOutgoing} (head : m.icmpTransmitted = o :: rest) (v4 : o.ipv6 = false)
    (routable : ∃ hop rs, IcmpRoute cfg m o hop rs)
    (opts : ∀ payload, (originOptions4 m (o.request payload)).length =
      4 * ((o.options.length + 3) / 4))
    (whole : ∀ payload, IcmpEncoded o payload →
      20 + 4 * ((o.options.length + 3) / 4) + payload.length ≤
        emtuS4 cfg m o.source o.destination o.tos)
    (h : Admitted cfg m .emitIcmp m') :
    ∃ payload, IcmpEncoded o payload ∧
      ((∃ P hop rs, Emits4 m (o.request payload) P ∧ FreshId m (o.request payload) P ∧
          NextHop cfg m false o.source o.destination o.tos hop rs ∧
          m' = ({ m with icmpTransmitted := rest } : Machine).sent4 cfg (o.request payload) P
            hop rs ∧ m'.Fits cfg) ∨
        (∃ id p hop rs, Fragments4 cfg m (o.request payload) id [p] ∧
          p.length = 20 + 4 * ((o.options.length + 3) / 4) + payload.length ∧
          NextHop cfg m false o.source o.destination o.tos hop rs ∧
          m' = ({ m with icmpTransmitted := rest } : Machine).sentFragments4 cfg
            (o.request payload) id [p] hop rs ∧ m'.Fits cfg)) := by
  cases h with
  | accept t room =>
    cases t with
    | emitIcmp4 o2 rest2 payload P hop rs head2 _ encoded emits _ fresh route =>
      rw [head] at head2
      cases head2
      have nh := route.1
      rw [v4] at nh
      exact ⟨payload, encoded, .inl ⟨P, hop, rs, emits, fresh, nh, rfl, room⟩⟩
    | emitIcmp4Fragments o2 rest2 payload packets id hop rs head2 _ encoded _ fragments planned
        route =>
      rw [head] at head2
      cases head2
      have nh := route.1
      rw [v4] at nh
      have w := whole payload encoded
      have fits : payload.length ≤ emtuS4 cfg m (o.request payload).source
          (o.request payload).destination (o.request payload).tos -
          (20 + (originOptions4 m (o.request payload)).length) := by
        rw [opts]
        change _ ≤ emtuS4 cfg m o.source o.destination o.tos - _
        omega
      rw [fragmentPlan4, plan4_one fits] at planned
      obtain ⟨p, rfl⟩ : ∃ p, packets = [p] := by
        cases packets with
        | nil => simp at planned
        | cons p rest =>
          cases rest with
          | nil => exact ⟨p, rfl⟩
          | cons _ _ => simp at planned
      simp only [List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true]
        at planned
      refine ⟨payload, encoded, .inr ⟨id, p, hop, rs, fragments,
        fragment_one_length fragments planned.1 ⟨planned.2.1, planned.2.2⟩ (opts payload), nh,
        ?_, room⟩⟩
      simp only [Machine.sentFragments4, request_protocol4 v4]
      rfl
    | emitIcmp6 o2 rest2 _ _ hop rs head2 family =>
      rw [head] at head2
      cases head2
      rw [v4] at family
      cases family
    | emitIcmp6Fragments o2 rest2 _ _ _ hop rs head2 family =>
      rw [head] at head2
      cases head2
      rw [v4] at family
      cases family
    | emitIcmpTooMany o2 rest2 payload hop rs head2 _ encoded _ _ large _ =>
      rw [head] at head2
      cases head2
      have := whole payload encoded
      omega
    | emitIcmpTooLarge o2 rest2 payload hop rs head2 _ encoded _ _ large =>
      rw [head] at head2
      cases head2
      have := whole payload encoded
      omega
    | emitIcmpNoRoute o2 rest2 _ head2 _ missing =>
      rw [head] at head2
      cases head2
      exact absurd routable missing
  | congested lower => exact lower.elim

/-- No `emitIcmp` of a whole IPv4 message is admitted when every
Identification is taken for its tuple (RFC 6864 4.3): the whole datagram
and its one fragment are both non-atomic. -/
theorem emit4_all_taken {cfg : Config} {m : Machine} {o : IcmpOutgoing}
    {rest : List IcmpOutgoing} (head : m.icmpTransmitted = o :: rest) (v4 : o.ipv6 = false)
    (routable : ∃ hop rs, IcmpRoute cfg m o hop rs)
    (opts : ∀ payload, (originOptions4 m (o.request payload)).length =
      4 * ((o.options.length + 3) / 4))
    (whole : ∀ payload, IcmpEncoded o payload →
      20 + 4 * ((o.options.length + 3) / 4) + payload.length ≤
        emtuS4 cfg m o.source o.destination o.tos)
    (all : ∀ payload id, id < 65536 → IdTaken m (o.request payload) id = true) :
    ¬ ∃ m', Admitted cfg m .emitIcmp m' := by
  rintro ⟨m', adm⟩
  obtain ⟨payload, -, cases⟩ := admitted_emit4_whole head v4 routable opts whole adm
  have live : ∀ id, id < 65536 → ∃ e ∈ m.recent,
      e.1 = Key.v4 (o.request payload).source (o.request payload).destination
        (o.request payload).protocol id ∧ m.now < e.2 := by
    intro id lt
    have := all payload id lt
    unfold IdTaken at this
    obtain ⟨e, mem, he⟩ := List.any_eq_true.mp this
    simp only [Bool.and_eq_true, decide_eq_true_eq] at he
    exact ⟨e, mem, he⟩
  rcases cases with ⟨P, -, -, emits, fresh, -⟩ | ⟨id, p, -, -, frag, -⟩
  · rcases fresh with atomic | unused
    · rw [emits.2.2.2.2.2.1] at atomic; cases atomic
    · obtain ⟨e, mem, key, now⟩ := live _ (IpRust.v4Identification_lt P)
      have := unused e mem key; omega
  · obtain ⟨lt, -, unused, -⟩ := frag
    obtain ⟨e, mem, key, now⟩ := live id lt
    have := unused e mem key; omega

end IpSpec

namespace IpRust

section WholeArm

variable {B : Type} (bytes : B → List U8)

/-- `goes_whole` on an IPv4 message: whether the datagram of `size` ICMP
octets with the padded options fits EMTU_S (`Transition.emitIcmp4`'s `fits`). -/
theorem goes_whole4_spec {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    (o : engine.IcmpOutgoing B) (oin : OutgoingIn bytes o)
    (o40 : (held bytes o.options).length ≤ 40)
    (sa d : U32) (hs : o.source = .V4 sa) (hd : o.destination = .V4 d)
    (size : U64) (hsize : size.val ≤ 2 ^ 32 - 1) :
    send.Ip.goes_whole inst s o size = ok (decide (20 + 4 * (((held bytes o.options).length + 3) / 4) +
      size.val ≤ IpSpec.emtuS4 (conf s.config Q S F H) m (a4 sa) (a4 d) o.tos.val)) := by
  obtain ⟨i, hi, hiv⟩ := held_len bytes inst.coreconvertAsRefSelfSliceU8Inst o.options oin.1
  obtain ⟨words, hw, hwv⟩ := ok_of_spec (UScalar.div_ceil.spec_bounds i 4#u64 (by simp))
  have wordsv : words.val = ((held bytes o.options).length + 3) / 4 := by
    have := hwv; rw [hiv] at this; simp at this; omega
  obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (U64.mul_spec (x := 4#u64) (y := words) (by scalar_tac))
  obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (U64.add_spec (x := 20#u64) (y := i1) (by scalar_tac))
  obtain ⟨i3, hi3, hi3v⟩ := ok_of_spec (U64.add_spec (x := i2) (y := size) (by scalar_tac))
  have i3v : i3.val = 20 + 4 * (((held bytes o.options).length + 3) / 4) + size.val := by
    simp at hi1v hi2v hi3v; rw [hi3v, hi2v, hi1v, wordsv]
  obtain ⟨e, he, hev⟩ := emtu_s4_spec inst bytes s m rel sa d o.tos
  unfold send.Ip.goes_whole
  simp only [hs, hd, hi, bind_ok, core.num.U64.div_ceil, hw, hi1, hi2, hi3, he]
  congr 1
  rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff, ← i3v, ← hev]
  exact UScalar.le_equiv _ _

/-- `first_too_large` with the head marked to go in fragments: false. -/
theorem first_too_large_frag {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (o : engine.IcmpOutgoing B) (xs : List (engine.IcmpOutgoing B))
    (holds : DequeProofs.Holds s.icmp (o :: xs)) (frag : o.fragment = true) :
    send.Ip.first_too_large inst s = ok false := by
  unfold send.Ip.first_too_large
  rw [DequeProofs.get_spec s.icmp (o :: xs) holds]
  simp [frag]

/-- `first_too_large` with an IPv4 head: whether it is not marked to go in
fragments and does not fit EMTU_S whole (`Transition.emitIcmpTooLarge`'s
`whole` and `large`). -/
theorem first_too_large4_spec {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    (o : engine.IcmpOutgoing B) (xs : List (engine.IcmpOutgoing B))
    (holds : DequeProofs.Holds s.icmp (o :: xs)) (oin : OutgoingIn bytes o)
    (o40 : (held bytes o.options).length ≤ 40)
    (sa d : U32) (hs : o.source = .V4 sa) (hd : o.destination = .V4 d) :
    send.Ip.first_too_large inst s = ok (!o.fragment && !decide (20 +
      4 * (((held bytes o.options).length + 3) / 4) + (8 + (held bytes o.message.data).length) ≤
        IpSpec.emtuS4 (conf s.config Q S F H) m (a4 sa) (a4 d) o.tos.val)) := by
  cases frag : o.fragment with
  | true => exact first_too_large_frag inst s o xs holds frag
  | false =>
    obtain ⟨n, hn, hnv⟩ := held_len bytes inst.coreconvertAsRefSelfSliceU8Inst o.message.data
      oin.2.1
    have ld : 8 + (held bytes o.message.data).length ≤ 2 ^ 32 - 1 := oin.2.2.2.2.2
    obtain ⟨size, hsize, hsizev⟩ := add_ok 8#u64 n (by
      rw [show (8#u64).val = 8 from rfl, hnv]; omega)
    have sizev : size.val = 8 + (held bytes o.message.data).length := by
      rw [hsizev, hnv]; rfl
    have goes := goes_whole4_spec bytes inst s m rel o oin o40 sa d hs hd size (by omega)
    rw [sizev] at goes
    unfold send.Ip.first_too_large
    rw [DequeProofs.get_spec s.icmp (o :: xs) holds]
    simp [frag, hn, hsize, goes]

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 2000000 in
/-- `encode_icmp` on an IPv4 message with a next hop that goes out whole:
the Identification the engine draws for its tuple (`fresh_id`), the ICMP
header (`icmp_header`, an encoding the spec accepts), the options as queued,
the data and the message's charge. -/
theorem encode_icmp4_whole {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    {draft : Draft → List U8} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    (o : engine.IcmpOutgoing B) (oin : OutgoingIn bytes o)
    (o40 : (held bytes o.options).length ≤ 40)
    (sa d : U32) (hs : o.source = .V4 sa) (hd : o.destination = .V4 d)
    (clean : IpSpec.thisNetwork4 (a4 d) = false ∧ IpSpec.loopback4 (a4 d) = false)
    (whole : 20 + 4 * (((held bytes o.options).length + 3) / 4) +
      (8 + (held bytes o.message.data).length) ≤
        IpSpec.emtuS4 (conf s.config Q S F H) m (a4 sa) (a4 d) o.tos.val) :
    ∃ c hdr body a len charge,
      send.Ip.fresh_id inst s sa d 1#u8 = ok c ∧
      IpSpec.IcmpEncoded (outgoing bytes o) (octets hdr.val ++ held bytes o.message.data) ∧
      held bytes body = held bytes o.message.data ∧ HeldIn bytes body ∧
      len.val ≤ 40 ∧ octets (a.val.take len.val) = held bytes o.options ∧
      charge.val = 1 + (outgoing bytes o).storage ∧
      send.Ip.encode_icmp inst s o = ok (c.map (fun dr =>
        (({ source := o.source, destination := o.destination, protocol := 1#u8, tos := o.tos,
            hop_limit := o.hop_limit, dont_fragment := false, id := dr.1, draws := dr.2,
            options := a, options_len := len, ext6 := .None } : send.Head),
          body, hdr, charge, false, true))) := by
  obtain ⟨n, hn, hnv⟩ := held_len bytes inst.coreconvertAsRefSelfSliceU8Inst o.message.data oin.2.1
  have ld : 8 + (held bytes o.message.data).length ≤ 2 ^ 32 - 1 := oin.2.2.2.2.2
  obtain ⟨size, hsize, hsizev⟩ := add_ok 8#u64 n (by
    rw [show (8#u64).val = 8 from rfl, hnv]; omega)
  have sizev : size.val = 8 + (held bytes o.message.data).length := by
    rw [hsizev, hnv]; rfl
  obtain ⟨i, hi, hiv⟩ := held_len bytes inst.coreconvertAsRefSelfSliceU8Inst o.options oin.1
  obtain ⟨words, hw, hwv⟩ := ok_of_spec (UScalar.div_ceil.spec_bounds i 4#u64 (by simp))
  have wordsv : words.val = ((held bytes o.options).length + 3) / 4 := by
    have := hwv; rw [hiv] at this; simp at this; omega
  obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (U64.mul_spec (x := 4#u64) (y := words) (by scalar_tac))
  obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (U64.add_spec (x := 20#u64) (y := i1) (by scalar_tac))
  obtain ⟨i3, hi3, hi3v⟩ := ok_of_spec (U64.add_spec (x := i2) (y := size) (by scalar_tac))
  have i3v : i3.val = 20 + 4 * (((held bytes o.options).length + 3) / 4) +
      (8 + (held bytes o.message.data).length) := by
    simp at hi1v hi2v hi3v; rw [hi3v, hi2v, hi1v, wordsv, sizev]
  obtain ⟨e, he, hev⟩ := emtu_s4_spec inst bytes s m rel sa d o.tos
  have goes : send.Ip.goes_whole inst s o size = ok true := by
    unfold send.Ip.goes_whole
    simp only [hs, hd, hi, bind_ok, core.num.U64.div_ceil, hw, hi1, hi2, hi3, he]
    have le : i3 ≤ e := (UScalar.le_equiv _ _).mpr (by rw [i3v, hev]; exact whole)
    simp [le]
  obtain ⟨y, hy, hyv⟩ := shift24 d
  have notBad : ¬ ((decide (y = 0#u32) || IpSpec.loopback4 (a4 d)) = true) := by
    rw [this_zero d y hyv, clean.1, clean.2]; simp
  obtain ⟨c, hc⟩ : ∃ c, send.Ip.fresh_id inst s sa d 1#u8 = ok c := by
    by_cases room : (EntropyProofs.view s.ids).pos + 32 ≤ EntropySpec.keystreamLength
    · obtain ⟨c, hc, -⟩ := fresh_id_spec inst bytes s m rel sa d 1#u8
        ((outgoing bytes o).request []) (by simp [IpSpec.IcmpOutgoing.request, outgoing, hs, addr])
        (by simp [IpSpec.IcmpOutgoing.request, outgoing, hd, addr])
        (by simp [IpSpec.IcmpOutgoing.request, outgoing_ipv6, hd, isV6]) room
      exact ⟨c, hc⟩
    · exact ⟨none, fresh_id_past_end inst s sa d 1#u8 room⟩
  obtain ⟨hdr, hhdr, enc⟩ := icmp_header_spec bytes laws o oin
  obtain ⟨sl, hsl, hslv⟩ := held_bytes bytes laws o.options oin.1
  obtain ⟨a, len, ha, l40, hav⟩ := options_of_spec sl
  have sll : sl.val.length = (held bytes o.options).length := by rw [← hslv, octets_length]
  have aopts : octets (a.val.take len.val) = held bytes o.options := by
    rw [← hslv]; simp only [octets, List.map_take, hav, List.take_of_length_le (by omega : sl.val.length ≤ 40)]
  obtain ⟨body, hbody, hbv, hbin⟩ := held_clone bytes laws o.message.data
  have la : (addr o.source).length ≤ 16 := by rw [length_addr]; split <;> omega
  have lb : (addr o.destination).length ≤ 16 := by rw [length_addr]; split <;> omega
  obtain ⟨oc, hoc, hocv⟩ := outgoing_charge bytes inst.coreconvertAsRefSelfSliceU8Inst o oin.1
    oin.2.1 (by omega)
  obtain ⟨charge, hch, hchv⟩ := add_ok 1#u64 oc (by rw [hocv, show (1#u64).val = 1 from rfl]; omega)
  refine ⟨c, hdr, body, a, len, charge, hc, enc, hbv, hbin oin.2.1, l40, aopts, ?_, ?_⟩
  · rw [hchv, hocv, outgoing_storage_eq bytes o oin]; rfl
  unfold send.Ip.encode_icmp
  simp only [hn, bind_ok, hsize, is_v6_spec, hd, hs, isV6, Bool.false_eq_true, ↓reduceIte, goes,
    hy, loopback4_spec, this_zero d y hyv, clean.1, clean.2, Bool.or_self, Bool.not_true,
    Bool.false_and, hc]
  cases c with
  | none => simp
  | some dr =>
    obtain ⟨id, draws⟩ := dr
    simp [hhdr, hsl, ha, hbody, hoc, hch]

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 4000000 in
/-- `emit_icmp` when the oldest message is IPv4, has a next hop and fits
EMTU_S whole (`Transition.emitIcmp4`), two-sided: under `Rel`, the stream's
room for eight draws, and `Kept` (the head's `OptionsOk`, `Kept.optionsOk`).
The engine draws the Identification
(`fresh_id`): none free for the tuple, it is busy and the spec admits
nothing (RFC 6864 4.3); otherwise the message goes out whole when the
result fits, and when it does not, the engine is unchanged and no
successor of any choice fits, the host's one fragment of the same length
included. -/
theorem emit_icmp_whole4 {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    {draft : Draft → List U8} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    (o : engine.IcmpOutgoing B) (xs : List (engine.IcmpOutgoing B))
    (holds : DequeProofs.Holds s.icmp (o :: xs)) (kept : IpSpec.Kept (conf s.config Q S F H) m)
    (sa d : U32) (hs : o.source = .V4 sa) (hd : o.destination = .V4 d)
    (routable : ∃ hop routes,
      IpSpec.IcmpRoute (conf s.config Q S F H) m (outgoing bytes o) hop routes)
    (whole : 20 + 4 * (((held bytes o.options).length + 3) / 4) +
      (8 + (held bytes o.message.data).length) ≤
        IpSpec.emtuS4 (conf s.config Q S F H) m (a4 sa) (a4 d) o.tos.val)
    (room : (EntropyProofs.view s.ids).pos + 32 ≤ EntropySpec.keystreamLength) :
    ∃ r s', send.Ip.emit_icmp inst s = ok (r, s') ∧ UpperStep bytes s m .emitIcmp r s' := by
  obtain ⟨head, oin⟩ := head_view bytes rel holds
  have optOk : OptionsOk (outgoing bytes o) := Kept.optionsOk kept (by rw [head]; simp)
  have v4 : (outgoing bytes o).ipv6 = false := by rw [outgoing_ipv6, hd]; rfl
  have o40 : (held bytes o.options).length ≤ 40 := optOk.1
  obtain ⟨valid, sec, size⟩ := optOk.2 v4
  obtain ⟨b, hb, biff⟩ := icmp_routable_spec bytes inst laws s m rel o oin optOk
  have bt : b = true := biff.mpr routable
  subst bt
  obtain ⟨hop0, rs0, route0⟩ := routable
  have vd : (outgoing bytes o).destination = a4 d := by simp [outgoing, hd, addr]
  have vs : (outgoing bytes o).source = a4 sa := by simp [outgoing, hs, addr]
  have clean := route0.2.2 v4
  rw [vd] at clean
  obtain ⟨c, hdr, body, a, len, charge, hc, enc, hbv, hbin, l40, aopts, chargev, henc⟩ :=
    encode_icmp4_whole bytes inst laws s m rel o oin o40 sa d hs hd clean whole
  have get0 : fictionet_core.deque.Deque.get s.icmp 0#usize = ok (some o) := by
    rw [DequeProofs.get_spec s.icmp (o :: xs) holds]; rfl
  have tl : send.Ip.first_too_large inst s = ok false := by
    rw [first_too_large4_spec bytes inst s m rel o xs holds oin o40 sa d hs hd]
    simp [whole]
  have plen := encoded_length bytes laws o oin enc
  have src4 : ∀ p, ((outgoing bytes o).request p).source.length = 4 := by
    intro p; show (outgoing bytes o).source.length = 4; rw [vs]; exact length_a4 sa
  have opts : ∀ p, (IpSpec.originOptions4 m ((outgoing bytes o).request p)).length =
      4 * (((outgoing bytes o).options.length + 3) / 4) := fun p =>
    ((IpSpec.sendOptions4_iff m _ (src4 p) o40).mpr ⟨valid, sec⟩).1
  have wholeSpec : ∀ p, IpSpec.IcmpEncoded (outgoing bytes o) p →
      20 + 4 * (((outgoing bytes o).options.length + 3) / 4) + p.length ≤
        IpSpec.emtuS4 (conf s.config Q S F H) m (outgoing bytes o).source
          (outgoing bytes o).destination (outgoing bytes o).tos := by
    intro p e
    have := encoded_length bytes laws o oin e
    rw [vs, vd]
    show 20 + 4 * (((held bytes o.options).length + 3) / 4) + p.length ≤
      IpSpec.emtuS4 (conf s.config Q S F H) m (a4 sa) (a4 d) o.tos.val
    omega
  have routable' : ∃ hop rs, IpSpec.IcmpRoute (conf s.config Q S F H) m (outgoing bytes o) hop rs :=
    ⟨hop0, rs0, route0⟩
  have reqS : ∀ p, ((outgoing bytes o).request p).source = a4 sa := fun p => vs
  have reqD : ∀ p, ((outgoing bytes o).request p).destination = a4 d := fun p => vd
  have reqP : ∀ p, ((outgoing bytes o).request p).protocol = (1#u8).val := fun p => by
    rw [IpSpec.request_protocol4 v4]; rfl
  rcases c with _ | ⟨id, draws⟩
  · -- No Identification is free.
    have all : ∀ p id, id < 65536 →
        IpSpec.IdTaken m ((outgoing bytes o).request p) id = true := fun p =>
      fresh_id_none inst bytes s m rel sa d 1#u8 _ (reqS p) (reqD p) (reqP p) room hc
    refine ⟨false, s, ?_, rfl, HandlesStep.refl s, ?_⟩
    · unfold send.Ip.emit_icmp send.Ip.first_routable send.Ip.encode_first
      simp [get0, hb, tl, henc]
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨trivial, IpSpec.emit4_all_taken head v4 routable' opts wholeSpec all⟩
  -- The Identification drawn.
  set payload := octets hdr.val ++ held bytes o.message.data with hpay
  obtain ⟨c', hc', choice⟩ := fresh_id_spec inst bytes s m rel sa d 1#u8
    ((outgoing bytes o).request payload) (reqS payload) (reqD payload) (reqP payload) room
  have e := hc'.symm.trans hc
  simp only [ok.injEq] at e
  subst e
  have free : IpSpec.IdTaken m ((outgoing bytes o).request payload) id.val = false := by
    simp only [Option.map_some] at choice
    exact IpSpec.idChoice_free choice.symm
  have drawsLe : draws.val ≤ 8 := by
    simp only [Option.map_some] at choice
    exact choiceOf_draws_le choice.symm
  obtain ⟨t, s', P, run, cfgEq, handles, icmpEq, ⟨d1, d2, d3, d4⟩, emits, ident, out⟩ :=
    transmit4_icmp_spec bytes inst laws s m rel o xs holds
      { source := o.source, destination := o.destination, protocol := 1#u8, tos := o.tos,
        hop_limit := o.hop_limit, dont_fragment := false, id := id, draws := draws,
        options := a, options_len := len, ext6 := .None }
      body hbin hdr sa d hs hd l40 ((outgoing bytes o).request payload) (reqS payload)
      (reqD payload) rfl (reqP payload) rfl rfl rfl aopts.symm valid (by rw [hbv]; rfl) (size payload enc)
      charge chargev ⟨free, by show _ + 4 * draws.val ≤ _; omega⟩
  unfold send.Ip.emit_icmp send.Ip.first_routable send.Ip.encode_first
  have v6d : isV6 o.destination = false := by rw [hd]; rfl
  simp [get0, hb, tl, henc, is_v6_spec, v6d, run]
  cases t
  · -- Not taken.
    simp only [Bool.false_eq_true, ↓reduceIte] at out ⊢
    obtain ⟨same, none⟩ := out
    refine .inl ⟨s', rfl, by rw [same], by rw [same]; exact HandlesStep.refl s, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨same, fun ⟨m', adm⟩ => ?_⟩
    obtain ⟨p, encp, cases⟩ := IpSpec.admitted_emit4_whole head v4 routable' opts wholeSpec adm
    have pe := IpSpec.Interface.icmpEncoded_unique (outgoing_queued bytes o oin) encp enc
    subst pe
    rcases cases with ⟨P', hop, rs', e', -, nh', rfl, fits⟩ |
      ⟨id', q, hop, rs', -, qlen, nh', rfl, fits⟩
    · exact none P' hop rs' e' nh' fits
    · have e0 : IpSpec.Emits4 ({ m with icmpTransmitted := xs.map (outgoing bytes) } : IpSpec.Machine)
          ((outgoing bytes o).request payload) P := emits
      exact none P hop rs' emits nh' ((IpSpec.fragment_one_fits
        (s := ({ m with icmpTransmitted := xs.map (outgoing bytes) } : IpSpec.Machine)) (id := id')
        (hop := hop) (rs := rs') (p := q) rfl e0 qlen).mp fits)
  · -- Taken.
    simp only [↓reduceIte] at out ⊢
    obtain ⟨hop, routes, nh, fits, relq, -⟩ := out
    obtain ⟨dq, hpop, hdq⟩ := DequeProofs.pop_front_spec s.icmp (o :: xs) holds
    rw [icmpEq, hpop]
    simp only [bind_ok]
    refine .inr ⟨{ s' with icmp := dq }, rfl, cfgEq, HandlesStep.of_same d1 d2 d3 d4, ?_⟩
    simp only [↓reduceIte]
    have fitsE : P.length ≤ IpSpec.emtuS4 (conf s.config Q S F H) m (outgoing bytes o).source
        (outgoing bytes o).destination (outgoing bytes o).tos := by
      have h1 : P.length = 20 + 4 * (((outgoing bytes o).options.length + 3) / 4) + payload.length :=
        emits.1
      have := wholeSpec payload enc
      show P.length ≤ _
      omega
    have nhI : IpSpec.NextHop (conf s.config Q S F H) m (outgoing bytes o).ipv6
        (outgoing bytes o).source (outgoing bytes o).destination (outgoing bytes o).tos hop
        routes := by rw [v4]; exact nh
    exact ⟨_, .accept (.emitIcmp4 m (outgoing bytes o) (xs.map (outgoing bytes)) payload P hop
      routes head v4 enc emits fitsE (IpSpec.idTaken_false (by rw [ident]; exact free))
      ⟨nhI, route0.2.1, route0.2.2⟩) fits, relq dq hdq⟩


/-- Spec side: for a routable IPv4 head that does not fit EMTU_S whole and is
not marked for fragmentation, every admitted `emitIcmp` hands it up refused
(`Transition.emitIcmpTooLarge`), with some encoding of the message as the
request's payload: the whole datagram does not fit (`emitIcmp4`'s `fits`),
and the fragment and too-many transitions need the mark. -/
theorem admitted_emit4_big {cfg : IpSpec.Config} {m m' : IpSpec.Machine}
    {o : IpSpec.IcmpOutgoing} {rest : List IpSpec.IcmpOutgoing}
    (head : m.icmpTransmitted = o :: rest)
    (v4 : o.ipv6 = false) (routable : ∃ hop rs, IpSpec.IcmpRoute cfg m o hop rs)
    (nofrag : o.fragment = false)
    (big : ∀ payload, IpSpec.IcmpEncoded o payload →
      IpSpec.emtuS4 cfg m o.source o.destination o.tos <
        20 + 4 * ((o.options.length + 3) / 4) + payload.length)
    (h : IpSpec.Admitted cfg m .emitIcmp m') :
    ∃ payload, IpSpec.IcmpEncoded o payload ∧
      m' = ({ m with icmpTransmitted := rest } : IpSpec.Machine).emit
        (.refused (o.request payload)) ∧ m'.Fits cfg := by
  cases h with
  | accept t room =>
    cases t with
    | emitIcmp4 o2 rest2 payload P hop rs head2 _ encoded emits fits =>
      rw [head] at head2
      cases head2
      have h1 : P.length = 20 + 4 * ((o.options.length + 3) / 4) + payload.length := emits.1
      have := big payload encoded
      omega
    | emitIcmp4Fragments o2 rest2 _ _ _ hop rs head2 _ _ fragment =>
      rw [head] at head2
      cases head2
      rw [nofrag] at fragment
      cases fragment
    | emitIcmp6 o2 rest2 _ _ hop rs head2 family =>
      rw [head] at head2
      cases head2
      rw [v4] at family
      cases family
    | emitIcmp6Fragments o2 rest2 _ _ _ hop rs head2 family =>
      rw [head] at head2
      cases head2
      rw [v4] at family
      cases family
    | emitIcmpTooMany o2 rest2 _ hop rs head2 _ _ fragment =>
      rw [head] at head2
      cases head2
      rw [nofrag] at fragment
      cases fragment
    | emitIcmpTooLarge o2 rest2 payload hop rs head2 _ encoded =>
      rw [head] at head2
      cases head2
      exact ⟨payload, encoded, rfl, room⟩
    | emitIcmpNoRoute o2 rest2 _ head2 _ missing =>
      rw [head] at head2
      cases head2
      exact absurd routable missing
  | congested lower => exact lower.elim

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 4000000 in
/-- `emit_icmp` when the oldest message is IPv4, has a next hop, does not
fit EMTU_S whole and is not marked for fragmentation, two-sided: under
`Rel`, `BufferLaws` and `Kept` (the head's `OptionsOk`). The message goes
back up refused (`refuse_first`, `Transition.emitIcmpTooLarge`) when that
fits; otherwise nothing changes and no step is admitted. -/
theorem emit_icmp_big4 {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    {draft : Draft → List U8} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    (o : engine.IcmpOutgoing B) (xs : List (engine.IcmpOutgoing B))
    (holds : DequeProofs.Holds s.icmp (o :: xs)) (kept : IpSpec.Kept (conf s.config Q S F H) m)
    (sa d : U32) (hs : o.source = .V4 sa) (hd : o.destination = .V4 d)
    (routable : ∃ hop routes,
      IpSpec.IcmpRoute (conf s.config Q S F H) m (outgoing bytes o) hop routes)
    (big : IpSpec.emtuS4 (conf s.config Q S F H) m (a4 sa) (a4 d) o.tos.val <
      20 + 4 * (((held bytes o.options).length + 3) / 4) +
        (8 + (held bytes o.message.data).length))
    (nofrag : o.fragment = false) :
    ∃ r s', send.Ip.emit_icmp inst s = ok (r, s') ∧ UpperStep bytes s m .emitIcmp r s' := by
  obtain ⟨head, oin⟩ := head_view bytes rel holds
  have optOk : OptionsOk (outgoing bytes o) := Kept.optionsOk kept (by rw [head]; simp)
  have v4 : (outgoing bytes o).ipv6 = false := by rw [outgoing_ipv6, hd]; rfl
  have o40 : (held bytes o.options).length ≤ 40 := optOk.1
  obtain ⟨b, hb, biff⟩ := icmp_routable_spec bytes inst laws s m rel o oin optOk
  have bt : b = true := biff.mpr routable
  subst bt
  obtain ⟨hop0, rs0, route0⟩ := routable
  have get0 : fictionet_core.deque.Deque.get s.icmp 0#usize = ok (some o) := by
    rw [DequeProofs.get_spec s.icmp (o :: xs) holds]; rfl
  have tl : send.Ip.first_too_large inst s = ok true := by
    rw [first_too_large4_spec bytes inst s m rel o xs holds oin o40 sa d hs hd]
    simp [nofrag, Nat.not_le.mpr big]
  have go : send.Ip.emit_icmp inst s = send.Ip.refuse_first inst s := by
    unfold send.Ip.emit_icmp send.Ip.first_routable
    simp [get0, hb, tl]
  have vd : (outgoing bytes o).destination = a4 d := by simp [outgoing, hd, addr]
  have vs : (outgoing bytes o).source = a4 sa := by simp [outgoing, hs, addr]
  have largeSpec : ∀ p, IpSpec.IcmpEncoded (outgoing bytes o) p →
      IpSpec.emtuS4 (conf s.config Q S F H) m (outgoing bytes o).source
          (outgoing bytes o).destination (outgoing bytes o).tos <
        20 + 4 * (((outgoing bytes o).options.length + 3) / 4) + p.length := by
    intro p e
    have := encoded_length bytes laws o oin e
    rw [vs, vd]
    show IpSpec.emtuS4 (conf s.config Q S F H) m (a4 sa) (a4 d) o.tos.val <
      20 + 4 * (((held bytes o.options).length + 3) / 4) + p.length
    omega
  have nofragS : (outgoing bytes o).fragment = false := nofrag
  obtain ⟨r, s'', p, hr, cfgEq', handles', encp, cases⟩ :=
    refuse_first_spec bytes inst laws s m rel o xs holds o40
  refine ⟨r, s'', by rw [go, hr], cfgEq', handles', ?_⟩
  cases r
  · simp only [Bool.false_eq_true, ↓reduceIte] at cases ⊢
    obtain ⟨same', nofit⟩ := cases
    refine ⟨same', fun ⟨m', adm⟩ => ?_⟩
    obtain ⟨p', encp', rfl, fits⟩ :=
      admitted_emit4_big head v4 ⟨hop0, rs0, route0⟩ nofragS largeSpec adm
    have pe := IpSpec.Interface.icmpEncoded_unique (outgoing_queued bytes o oin) encp' encp
    subst pe
    exact nofit fits
  · simp only [↓reduceIte] at cases ⊢
    obtain ⟨fit, rel'⟩ := cases
    exact ⟨_, .accept (.emitIcmpTooLarge m (outgoing bytes o) (xs.map (outgoing bytes))
      p hop0 rs0 head v4 encp nofragS route0 (largeSpec p encp)) fit, rel'⟩

end WholeArm

end IpRust

#print axioms IpRust.anyKind_extend
#print axioms IpRust.strict_area_spec
#print axioms IpRust.icmp_routable_spec
#print axioms IpRust.outgoing_storage_eq
#print axioms IpRust.refuse_first_spec
#print axioms IpSpec.admitted_no_route
#print axioms IpSpec.admitted_empty
#print axioms IpRust.emit_icmp_empty
#print axioms IpRust.emit_icmp_no_route
#print axioms IpRust.frame_of4_icmp_spec
#print axioms IpRust.pop_rel
#print axioms IpRust.transmit4_icmp_spec
#print axioms IpSpec.admitted_emit4_whole
#print axioms IpSpec.emit4_all_taken
#print axioms IpRust.encode_icmp4_whole
#print axioms IpRust.emit_icmp_whole4
#print axioms IpRust.goes_whole4_spec
#print axioms IpRust.first_too_large_frag
#print axioms IpRust.first_too_large4_spec
#print axioms IpRust.admitted_emit4_big
#print axioms IpRust.emit_icmp_big4
