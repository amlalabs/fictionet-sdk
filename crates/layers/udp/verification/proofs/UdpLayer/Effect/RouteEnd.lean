import DatagramsInterface.Effect.Octet
import FictionetInterfaceDatagrams.Groups.route_end_loop
import Ip.Facts.EncodeUnique
import Ip.Facts.HostRules
import Library
import Udp.Spec.ProtoSpec
import UdpLayer.Lemmas.Rfc.Octets

/-! # `route_end`, the one place proofs read it

It answers the last address of the first source route among the options that is not used up, as `rfc/udp`'s
`sourceRouted` finds it. -/

open Aeneas Aeneas.Std Result
open fictionet_interface_datagrams
open FictionetSpec.Ip (Bytes frameIpv4Options decodeIpv4Option natBytes addrList routeLen Ipv4Option.incompleteRoute)
open FictionetSpec.Ip.Witness (frame_tlv)
open FictionetSpec.Ip.Host (beNat_slice4 natBytes_addr4)
open UdpLayerRfc

set_option autoImplicit false

namespace UdpEffect

/-- The last address of a source route among `options` that is not used up, as the text finds it. -/
abbrev routedTo (pos : Nat) (options : Bytes) : Option (BitVec 32) :=
  (frameIpv4Options pos options).items.findSome? (Udp.sourceRouted.routeEnd <| decodeIpv4Option ·.2)

/-- The last address of a list of whole addresses. -/
private theorem last_address {data : Bytes} (one : 4 ≤ data.length) : ∃ last, (addrList data).getLast? = some last ∧
    natBytes 4 last.toNat = FictionetSpec.Ip.slice data (4 * (data.length / 4 - 1)) 4 := by
  refine ⟨_, by rw [addrList, List.getLast?_map, List.getLast?_range, ite_eq_right (by omega)]; rfl, ?_⟩
  dsimp only
  rw [← beNat_slice4]
  exact natBytes_addr4 _ (by simp [FictionetSpec.Ip.slice]; omega)

/-- An option of one octet names no route, and the options go on behind it, or end. -/
private theorem routedTo_single (pos : Nat) {kind : UInt8} (rest : Bytes) (single : kind.toNat ≤ 1) :
    routedTo pos (kind :: rest) = if kind.toNat = 0 then none else routedTo (pos + 1) rest := by
  unfold routedTo
  conv => lhs; unfold frameIpv4Options
  split
  · rfl
  · rw [ite_eq_left (by omega)]; rfl

/-- An option that is not whole ends them. -/
private theorem routedTo_broken (pos : Nat) {kind : UInt8} {rest : Bytes} (longer : ¬ kind.toNat ≤ 1)
    (broken : ∀ len data, rest = len :: data → len.toNat < 2 ∨ len.toNat - 2 > data.length) :
    routedTo pos (kind :: rest) = none := by
  unfold routedTo frameIpv4Options
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  cases rest with
  | nil => rfl
  | cons len data => simp only [broken len data rfl, ↓reduceIte, List.findSome?_nil]

/-- A whole option of several octets: a source route that is not used up names its last address. -/
private theorem routedTo_whole (pos : Nat) {kind len : UInt8} {data : Bytes} (longer : ¬ kind.toNat ≤ 1)
    (whole : ¬ (len.toNat < 2 ∨ len.toNat - 2 > data.length)) :
    routedTo pos (kind :: len :: data) =
      if (kind.toNat = 131 ∨ kind.toNat = 137) ∧ 7 ≤ len.toNat ∧ (data.headD 0).toNat ≤ 3 + 4 * ((len.toNat - 3) / 4) then
        (addrList ((data.take (len.toNat - 2)).drop 1)).getLast?
      else routedTo (pos + len.toNat) (data.drop (len.toNat - 2)) := by
  have head (some_ : 3 ≤ len.toNat) : FictionetSpec.Ip.byteAt (data.take (len.toNat - 2)) 0 = (data.headD 0).toNat := by
    cases data <;> simp [FictionetSpec.Ip.byteAt, show len.toNat - 2 = len.toNat - 3 + 1 by omega]
  have size : ((data.take (len.toNat - 2)).drop 1).length = len.toNat - 3 := by simp; omega
  unfold routedTo
  rw [frame_tlv (by omega) (by omega) whole]
  simp only [List.findSome?_cons]
  by_cases route : kind.toNat = 131 ∨ kind.toNat = 137
  · have decoded : Udp.sourceRouted.routeEnd (decodeIpv4Option (.tlv kind.toNat len.toNat (data.take (len.toNat - 2)))) =
        if FictionetSpec.Ip.byteAt (data.take (len.toNat - 2)) 0 ≤
            3 + 4 * (addrList ((data.take (len.toNat - 2)).drop 1)).length then
          (addrList ((data.take (len.toNat - 2)).drop 1)).getLast? else none := by
      rcases route with is | is <;>
        simpa [decodeIpv4Option, is, Udp.sourceRouted.routeEnd, Ipv4Option.incompleteRoute, routeLen] using
          if_congr decide_eq_true_iff rfl rfl
    rw [decoded]
    generalize (data.take (len.toNat - 2)).drop 1 = path at size
    have count : (addrList path).length = (len.toNat - 3) / 4 := by simp [addrList, size]
    rw [count]
    by_cases some_ : 7 ≤ len.toNat
    · obtain ⟨last, is, _⟩ := last_address (data := path) (by omega)
      rw [head (by omega), is]
      by_cases used : (data.headD 0).toNat ≤ 3 + 4 * ((len.toNat - 3) / 4)
      · rw [ite_eq_left used, ite_eq_left ⟨route, some_, used⟩]
      · rw [ite_eq_right used, ite_eq_right fun ⟨_, _, not_⟩ => used not_]
    · rw [List.eq_nil_of_length_eq_zero (count.trans (by omega)), List.getLast?_nil, ite_self,
        ite_eq_right fun ⟨_, not_, _⟩ => some_ not_]
  · have other : Udp.sourceRouted.routeEnd
        (decodeIpv4Option (.tlv kind.toNat len.toNat (data.take (len.toNat - 2)))) = none := by
      rw [not_or] at route
      simp only [decodeIpv4Option, route.1, route.2, ↓reduceIte]
      repeat' split
      all_goals rfl
    rw [other, ite_eq_right fun ⟨not_, _⟩ => route not_]

/-- What `option_end` answers inside the options: where the next one starts. -/
private theorem option_end_eq {options : Slice U8} {at_ : Usize} (short : options.length ≤ 65535)
    (inside : at_.val < options.length) : ∃ next, option_end options at_ = ok next ∧ next.val =
      if (options.val.getD at_.val 0#u8).val = 0 then options.length
      else if (options.val.getD at_.val 0#u8).val = 1 then at_.val + 1
      else if (options.val.getD (at_.val + 1) 0#u8).val < 2 then options.length
      else at_.val + (options.val.getD (at_.val + 1) 0#u8).val := by
  unfold option_end
  obtain ⟨second, add, second_is⟩ := Library.ok_of_spec (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
  have second_is : second.val = at_.val + 1 := second_is
  have zero (x : U8) : x = 0#u8 ↔ x.val = 0 := by scalar_tac
  have one (x : U8) : x = 1#u8 ↔ x.val = 1 := by scalar_tac
  simp only [DatagramsEffect.octet_eq, bind_ok, add, second_is, lift, zero, one]
  split
  · exact ⟨_, rfl, by simp⟩
  split
  · exact ⟨_, rfl, second_is⟩
  split
  · exact ⟨_, rfl, by rw [ite_eq_left (by scalar_tac)]; simp⟩
  · obtain ⟨next, ran, is⟩ := Library.ok_of_spec (Usize.add_spec (x := at_)
      (y := UScalar.cast .Usize (options.val.getD (at_.val + 1) 0#u8)) (by scalar_tac))
    exact ⟨_, ran, by rw [ite_eq_right (by scalar_tac), is]; simp⟩

/-- The option at `at_`, of type `kind` and with the length octet `len`, is a source route that is not used up. -/
private structure RouteAt (options : List U8) (at_ next : Nat) (kind len : U8) : Prop where
  route : kind.val = 131 ∨ kind.val = 137
  some_ : 7 ≤ len.val
  inside : next ≤ options.length
  unused : (options.getD (at_ + 2) 0#u8).val ≤ 3 + 4 * ((len.val - 3) / 4)

private theorem asks_route (kind : U8) : (match kind with
    | 131#uscalar => ok true
    | 137#uscalar => ok true
    | _ => ok false : Result Bool) = ok (decide (kind.val = 131 ∨ kind.val = 137)) := by
  split
  · rfl
  · rfl
  · rename_i one two
    rw [decide_eq_false (by rintro (is | is); exacts [one (UScalar.eq_of_val_eq is), two (UScalar.eq_of_val_eq is)])]

/-- One turn of the loop, at an option whose next one starts at `next`. -/
private theorem route_end_loop_turn {options : Slice U8} {at_ next : Usize} {kind len : U8}
    (short : options.length ≤ 65535) (first : options.val[at_.val]? = some kind)
    (second : options.val.getD (at_.val + 1) 0#u8 = len) (ends : option_end options at_ = ok next)
    (whole : kind.val = 131 ∨ kind.val = 137 → 7 ≤ len.val → next.val = at_.val + len.val) :
    (RouteAt options.val at_.val next.val kind len ∧ ∃ last : Std.Array U8 4#usize,
      route_end_loop options at_ = ok (some last) ∧
        last.val = (options.val.drop (at_.val + 4 * ((len.val - 3) / 4) - 1)).take 4) ∨
    (¬ RouteAt options.val at_.val next.val kind len ∧
      route_end_loop options at_ = route_end_loop options next) := by
  obtain ⟨inside, kind_is⟩ := List.getElem?_eq_some_iff.1 first
  have reads {i : Usize} (inside : i.val < options.val.length) :
      Slice.index_usize options i = ok options.val[i.val] := by
    obtain ⟨_, read, rfl⟩ := Library.ok_of_spec (Slice.index_usize_spec options i inside)
    exact read
  obtain ⟨at1, add, at1_is⟩ := Library.ok_of_spec (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
  have at1_is : at1.val = at_.val + 1 := at1_is
  have total : (Slice.len options).val = options.val.length := by simp
  have turn := route_end_loop.eq_def options at_
  simp only [show at_ < Slice.len options by scalar_tac, ↓reduceIte, ends, reads inside, kind_is, add,
    DatagramsEffect.octet_eq, at1_is, second, bind_ok] at turn
  replace turn := turn.trans (congrArg (Std.bind · _) (asks_route kind))
  rw [turn, bind_ok]
  clear turn
  by_cases route : kind.val = 131 ∨ kind.val = 137
  swap
  · exact .inr ⟨fun here => route here.route, by simp [route]⟩
  by_cases some_ : 7 ≤ len.val
  swap
  · exact .inr ⟨fun here => some_ here.some_, by simp [route, show ¬ len ≥ 7#u8 by scalar_tac]⟩
  by_cases fits : next.val ≤ options.val.length
  swap
  · exact .inr ⟨fun here => fits here.inside, by
      simp [route, show len ≥ 7#u8 by scalar_tac, show ¬ next ≤ Slice.len options by scalar_tac]⟩
  have next_is := whole route some_
  simp only [route, decide_true, ↓reduceIte, show len ≥ 7#u8 by scalar_tac, show next ≤ Slice.len options by scalar_tac]
  have more : 1 ≤ (len.val - 3) / 4 := by omega
  obtain ⟨long, ran, long_is, -⟩ := Library.ok_of_spec (Usize.sub_spec (x := next) (y := at_) (by omega))
  rw [ran, bind_ok]
  obtain ⟨long1, ran, long1_is⟩ := Library.ok_of_spec (Usize.add_spec (x := long) (y := 1#usize) (by scalar_tac))
  rw [ran, bind_ok]
  obtain ⟨rest, ran, rest_is⟩ := Library.ok_of_spec (UScalar.rem_spec long1 (y := 4#usize) (by decide))
  rw [ran, bind_ok]
  replace rest_is : rest.val = (len.val + 1) % 4 := by
    have : long1.val = long.val + 1 := long1_is
    rw [rest_is, this]; simp; omega
  obtain ⟨last, ran, last_is, -⟩ := Library.ok_of_spec (Usize.sub_spec (x := next) (y := rest) (by omega))
  rw [ran, bind_ok]
  replace last_is : last.val = at_.val + 3 + 4 * ((len.val - 3) / 4) := by omega
  obtain ⟨third, ran, third_is⟩ := Library.ok_of_spec (Usize.add_spec (x := at_) (y := 2#usize) (by scalar_tac))
  replace third_is : third.val = at_.val + 2 := third_is
  rw [ran, bind_ok, reads (by omega)]
  obtain ⟨room, ran, room_is, -⟩ := Library.ok_of_spec (Usize.sub_spec (x := last) (y := at_) (by omega))
  simp only [lift, ran, bind_ok]
  have pointer : (options.val.getD (at_.val + 2) 0#u8) = options.val[third.val]'(by omega) := by
    simp [third_is, show at_.val + 2 < options.val.length by omega]
  by_cases unused : (options.val[third.val]'(by omega)).val ≤ room.val
  swap
  · exact .inr ⟨fun here => unused (by rw [← pointer]; have := here.unused; omega), ite_eq_right (by scalar_tac)⟩
  rw [ite_eq_left (by scalar_tac)]
  refine .inl ⟨⟨route, some_, fits, by rw [pointer]; omega⟩, ?_⟩
  have back (k : Usize) (at_most : k.val ≤ 4) (one : 1 ≤ k.val) : ∃ i, last - k = ok i ∧ i.val = last.val - k.val := by
    obtain ⟨i, ran, is, -⟩ := Library.ok_of_spec (Usize.sub_spec (x := last) (y := k) (by omega))
    exact ⟨i, ran, is⟩
  obtain ⟨i4, ran4, is4⟩ := back 4#usize (by simp) (by simp)
  obtain ⟨i3, ran3, is3⟩ := back 3#usize (by simp) (by simp)
  obtain ⟨i2, ran2, is2⟩ := back 2#usize (by simp) (by simp)
  obtain ⟨i1, ran1, is1⟩ := back 1#usize (by simp) (by simp)
  simp at is1 is2 is3 is4
  rw [ran4, bind_ok, reads (by omega), bind_ok, ran3, bind_ok, reads (by omega), bind_ok, ran2, bind_ok,
    reads (by omega), bind_ok, ran1, bind_ok, reads (by omega), bind_ok]
  refine ⟨_, rfl, ?_⟩
  rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega),
    List.drop_eq_getElem_cons (by omega)]
  simp only [Array.make, List.take_succ_cons, List.take_zero]
  show [_, _, _, _] = _
  congr! 5 <;> omega

/-- **`route_end` finds what the text finds**, whatever the octets. -/
private theorem route_end_loop_spec {options : Slice U8} (short : options.length ≤ 65535) :
    ∀ (left : Nat) (at_ : Usize) (pos : Nat), options.length - at_.val ≤ left →
      ∃ last, route_end_loop options at_ = ok last ∧
        last.map (octs ·.val) = (routedTo pos (octs (options.val.drop at_.val))).map (natBytes 4 ·.toNat) := by
  intro left
  induction left with
  | zero =>
    intro at_ pos done
    exact ⟨none, by rw [route_end_loop]; simp [show ¬ at_ < Slice.len options by scalar_tac],
      by rw [List.drop_eq_nil_of_le (by scalar_tac)]; simp [routedTo, frameIpv4Options]⟩
  | succ left ih =>
    intro at_ pos less
    by_cases inside : at_.val < options.val.length
    swap
    · exact ih at_ pos (by simp only [Slice.length] at *; omega)
    obtain ⟨next, ends, next_is⟩ := option_end_eq short inside
    obtain ⟨kind, first⟩ : ∃ kind, options.val[at_.val]? = some kind := ⟨_, List.getElem?_eq_getElem inside⟩
    generalize second : options.val.getD (at_.val + 1) 0#u8 = len at next_is
    rw [show options.val.getD at_.val 0#u8 = kind by simp [List.getD, first]] at next_is
    have parts : options.val.drop at_.val = kind :: options.val.drop (at_.val + 1) := by
      rw [List.drop_eq_getElem_cons inside, (List.getElem?_eq_some_iff.1 first).2]
    have grows : at_.val < next.val := by
      simp only [Slice.length] at next_is
      split at next_is
      · omega
      split at next_is
      · omega
      split at next_is <;> omega
    have on := fun pos => ih next pos (by simp only [Slice.length] at *; omega)
    have stop (over : options.val.length ≤ next.val) : ∃ last, route_end_loop options next = ok last ∧
        last.map (octs ·.val) = none := by
      obtain ⟨last, ran, is⟩ := on 0
      exact ⟨last, ran, by rw [is, List.drop_eq_nil_of_le over]; simp [routedTo, frameIpv4Options]⟩
    rw [parts, List.map_cons]
    have turn := route_end_loop_turn short first second ends (by grind)
    by_cases single : kind.val ≤ 1
    · have other : ¬ RouteAt options.val at_.val next.val kind len := fun here => by have := here.route; omega
      rw [routedTo_single (kind := ⟨kind.bv⟩) _ _ single, (turn.resolve_left fun here => other here.1).2]
      by_cases zero : kind.val = 0
      · rw [ite_eq_left (c := (⟨kind.bv⟩ : UInt8).toNat = 0) zero]
        exact stop (by rw [ite_eq_left zero] at next_is; exact next_is.ge)
      · rw [ite_eq_right (c := (⟨kind.bv⟩ : UInt8).toNat = 0) zero]
        rw [ite_eq_right zero, ite_eq_left (by omega)] at next_is
        rw [← next_is]
        exact on _
    rw [ite_eq_right (by omega), ite_eq_right (by omega)] at next_is
    by_cases whole : 2 ≤ len.val ∧ at_.val + len.val ≤ options.val.length
    swap
    · have over : options.val.length ≤ next.val := by
        simp only [Slice.length] at next_is; split at next_is <;> omega
      have other : ¬ RouteAt options.val at_.val next.val kind len := fun here => by
        have := here.some_; have := here.inside
        rw [ite_eq_right (by omega)] at next_is; omega
      rw [routedTo_broken (kind := ⟨kind.bv⟩) _ single fun l data is => ?_, (turn.resolve_left fun here => other here.1).2]
      · exact stop over
      have len_is : l.toNat = len.val := by
        have := congrArg (·.head?) is
        simp only [List.head?_map, List.head?_drop, List.head?_cons] at this
        rw [← second, List.getD]
        cases read : options.val[at_.val + 1]? <;> simp [read] at this
        simp [← this]
      have size := congrArg List.length is
      simp only [List.length_map, List.length_drop, List.length_cons] at size
      omega
    have inside1 : at_.val + 1 < options.val.length := by omega
    have len_is : options.val[at_.val + 1] = len := by rw [← second]; simp [List.getD, inside1]
    rw [ite_eq_right (by omega)] at next_is
    rw [List.drop_eq_getElem_cons inside1, len_is, List.map_cons, routedTo_whole (kind := ⟨kind.bv⟩) (len := ⟨len.bv⟩) _ single
      (by simp only [List.length_map, List.length_drop]; show ¬ (len.val < 2 ∨ len.val - 2 > _); omega)]
    have pointer : ((octs (options.val.drop (at_.val + 1 + 1))).headD 0).toNat = (options.val.getD (at_.val + 2) 0#u8).val := by
      rw [List.headD_eq_head?_getD, List.head?_map, List.head?_drop, List.getD]
      cases options.val[at_.val + 1 + 1]? <;> rfl
    rw [pointer]
    show ∃ last, _ ∧ _ = Option.map _ (if (kind.val = 131 ∨ kind.val = 137) ∧ 7 ≤ len.val ∧ _ then
      (addrList (((octs (options.val.drop (at_.val + 1 + 1))).take (len.val - 2)).drop 1)).getLast?
      else routedTo (pos + len.val) ((octs (options.val.drop (at_.val + 1 + 1))).drop (len.val - 2)))
    rcases turn with ⟨here, last, ran, last_is⟩ | ⟨other, ran⟩
    · have := here.some_
      have size : (((octs (options.val.drop (at_.val + 1 + 1))).take (len.val - 2)).drop 1).length = len.val - 3 := by
        simp only [List.length_drop, List.length_take, List.length_map]; omega
      obtain ⟨final, is, value⟩ := last_address (by rw [size]; omega)
      rw [ite_eq_left ⟨here.route, here.some_, here.unused⟩, is]
      refine ⟨_, ran, ?_⟩
      rw [Option.map_some, Option.map_some, value, last_is, size]
      simp only [FictionetSpec.Ip.slice, ← List.map_drop, ← List.map_take, List.drop_take, List.take_take, List.drop_drop]
      congr 3
      · omega
      · congr 1; omega
    · rw [ite_eq_right fun ⟨route, some_, unused⟩ => other ⟨route, some_, by omega, unused⟩, ran, ← List.map_drop,
        List.drop_drop, show at_.val + 1 + 1 + (len.val - 2) = next.val by omega]
      exact on _

/-- `route_end` answers the last address of the first source route among the options that is not used up. -/
theorem route_end_spec {options : Slice U8} (short : options.length ≤ 65535) (pos : Nat) :
    ∃ last, route_end options = ok last ∧
      last.map (octs ·.val) = (routedTo pos (octs options.val)).map (natBytes 4 ·.toNat) := by
  simpa using route_end_loop_spec short _ 0#usize pos le_rfl

end UdpEffect
