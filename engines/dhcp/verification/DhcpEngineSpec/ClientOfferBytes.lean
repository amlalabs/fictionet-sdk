import DhcpEngineSpec.ClientCapacity
import DhcpEngineSpec.ClientProgress
import DhcpSpecFacts
import DhcpWork

namespace DhcpEngineSpec.ClientOfferBytes

open Dhcp (Bytes)

private def optionBytes (b : Option Bytes) : Nat := (b.getD []).length

private theorem collect_sum_cons (code : UInt8) (payload : Bytes)
    (xs : List (UInt8 × Bytes)) {codes : List UInt8} (distinct : codes.Nodup) :
    (codes.map (fun c => optionBytes (Dhcp.collect ((code, payload) :: xs) c))).sum =
      (codes.map (fun c => optionBytes (Dhcp.collect xs c))).sum +
        (if code ∈ codes then payload.length else 0) := by
  induction codes with
  | nil => simp
  | cons c cs ih =>
    obtain ⟨hf, ht⟩ := List.nodup_cons.mp distinct
    have rest := ih ht
    simp only [List.map_cons, List.sum_cons]
    rw [rest, DhcpSpecFacts.collect_cons]
    by_cases h : code = c
    · subst c
      simp only [hf, ↓reduceIte, optionBytes, DhcpSpecFacts.joinO_getD, Option.getD_some,
        List.length_append, List.mem_cons, true_or, Nat.add_zero]
      omega
    · simp only [h, ↓reduceIte, List.mem_cons, false_or]
      omega

private theorem collect_sum_bound (xs : List (UInt8 × Bytes)) {codes : List UInt8}
    (distinct : codes.Nodup) :
    (codes.map (fun c => optionBytes (Dhcp.collect xs c))).sum ≤
      Dhcp.Work.instanceBytes xs := by
  induction xs with
  | nil =>
    simp only [Dhcp.Work.instanceBytes, DhcpSpecFacts.collect_nil]
    induction codes with
    | nil => simp
    | cons c cs ih => simp [optionBytes]
  | cons x xs ih =>
    obtain ⟨code, payload⟩ := x
    rw [collect_sum_cons code payload xs distinct]
    simp only [Dhcp.Work.instanceBytes]
    split <;> omega

private theorem scan_bound (b : Bytes) :
    Dhcp.Work.instanceBytes (Dhcp.scan b).insts ≤ b.length := by
  obtain ⟨_, h⟩ := Dhcp.Work.scan_evaluates b
  exact Dhcp.Work.scan_instance_bound h

private theorem overloaded_bound {a : Dhcp.Area} {r : Dhcp.Reject} {b : Bytes}
    {s : Dhcp.AreaScan} (h : Dhcp.scanOverloaded a r b = .ok s) :
    Dhcp.Work.instanceBytes s.insts ≤ b.length := by
  unfold Dhcp.scanOverloaded at h
  cases stop : (Dhcp.scan b).stop <;> simp only [stop, Except.ok.injEq] at h
  · cases h
    exact scan_bound b
  · cases h
    exact scan_bound b
  · cases h

private theorem field_bound (a : Dhcp.Area) (b : Bytes) :
    (Interface.fieldText (Dhcp.textField a b).1).length ≤ b.length := by
  exact (List.takeWhile_prefix (l := b) (· != 0)).length_le

private theorem file_bound {b : Bytes} {ov : Option Dhcp.Overload} {s : Dhcp.AreaScan}
    (h : DhcpSpecFacts.FileIs b ov s) :
    Dhcp.Work.instanceBytes s.insts ≤ 128 := by
  unfold DhcpSpecFacts.FileIs at h
  split at h
  · exact (overloaded_bound h).trans (by simp [Dhcp.slice, List.length_take])
  · subst s
    simp [Dhcp.Work.instanceBytes]

private theorem sname_bound {b : Bytes} {ov : Option Dhcp.Overload} {s : Dhcp.AreaScan}
    (h : DhcpSpecFacts.SnameIs b ov s) :
    Dhcp.Work.instanceBytes s.insts ≤ 64 := by
  unfold DhcpSpecFacts.SnameIs at h
  split at h
  · exact (overloaded_bound h).trans (by simp [Dhcp.slice, List.length_take])
  · subst s
    simp [Dhcp.Work.instanceBytes]

open Dhcp DhcpSpecFacts in
private theorem decode_shape {b : Bytes} {rd : Dhcp.Reading} (h : Dhcp.decode b = .ok rd) :
    ∃ ov fs ss, FixedOk b ∧ AreasOk b ov fs ss ∧ rd.msg = msgOf b (opOf b) ov (instsOf b fs ss) := by
  have noError {e : Dhcp.Reject} (he : Dhcp.decode b = .error e) : False := by
    rw [h] at he
    cases he
  by_cases hlo : b.length < optionsOffset + 4
  · exact (noError (decode_tooShort b hlo)).elim
  by_cases hhi : 65507 < b.length
  · exact (noError (decode_tooLong b hlo hhi)).elim
  by_cases hop : OpOk b
  swap
  · exact (noError (decode_badOp b hlo hhi hop)).elim
  by_cases hh : 16 < (byteAt b 2).toNat
  · exact (noError (decode_badHlen b hlo hhi hop hh)).elim
  by_cases hc : slice b optionsOffset 4 = cookie
  swap
  · exact (noError (decode_badCookie b hlo hhi hop hh hc)).elim
  have hf : FixedOk b := ⟨hlo, hhi, hop, hh, hc⟩
  by_cases hs : (scan (b.drop (optionsOffset + 4))).stop = .overrun
  · exact (noError (decode_optionsOverrun b hf hs)).elim
  cases ho : overloadOf (scan (b.drop (optionsOffset + 4))).insts with
  | error e => exact (noError (decode_badOverload b hf hs ⟨e, ho⟩)).elim
  | ok ov =>
    have hoo : OptionsOk b ov := ⟨hs, ho⟩
    by_cases hfo : usesFile ov = true ∧ (scan (slice b fileOffset 128)).stop = .overrun
    · have he : scanOverloaded .file .fileOverrun (slice b fileOffset 128) =
          .error .fileOverrun := by simp [scanOverloaded, hfo.2]
      exact (noError (decode_fileOverrun b hf ov hoo _ hfo.1 he)).elim
    obtain ⟨fs, hfs⟩ := fileIs_of b ov (fun hu hst => hfo ⟨hu, hst⟩)
    by_cases hso : usesSname ov = true ∧ (scan (slice b snameOffset 64)).stop = .overrun
    · have he : scanOverloaded .sname .snameOverrun (slice b snameOffset 64) =
          .error .snameOverrun := by simp [scanOverloaded, hso.2]
      exact (noError (decode_snameOverrun b hf ov hoo fs hfs _ hso.1 he)).elim
    obtain ⟨ss, hss⟩ := snameIs_of b ov (fun hu hst => hso ⟨hu, hst⟩)
    have ha : AreasOk b ov fs ss := ⟨hoo, hfs, hss⟩
    cases h52 : (fs.insts ++ ss.insts).any (fun p => p.1 == 52) with
    | true => exact (noError (decode_outside b hf ov fs ss ha h52)).elim
    | false =>
      cases he : collect (instsOf b fs ss) 53 with
      | none => exact (noError (decode_noType b hf ov fs ss ha h52 he)).elim
      | some v =>
        by_cases hd : ∃ t, Kind.messageType.decode v = some (.messageType t)
        · obtain ⟨t, hd⟩ := hd
          obtain ⟨reading, hr, hm⟩ := decode_ok b hf ov fs ss ha h52 v he t hd
          rw [h] at hr
          cases hr
          exact ⟨ov, fs, ss, hf, ha, hm⟩
        · exact (noError (decode_badType b hf ov fs ss ha h52 v he (fun t ht => hd ⟨t, ht⟩))).elim

/-- The wire decoder only retains options taken from the three option
areas. A fixed field interpreted as text cannot exceed its field width. -/
theorem decode_storage {b : Bytes} {rd : Dhcp.Reading} (h : Dhcp.decode b = .ok rd) :
    rd.msg.hwAddr.length ≤ 16 ∧
    (Interface.fieldText rd.msg.sname).length ≤ 64 ∧
    (Interface.fieldText rd.msg.file).length ≤ 128 ∧
    b.length ≤ 65507 ∧ ∃ insts, rd.msg.opts = Dhcp.collect insts ∧
      Dhcp.Work.instanceBytes insts ≤ b.length := by
  obtain ⟨ov, fs, ss, hf, ha, hm⟩ := decode_shape h
  rw [hm]
  refine ⟨?_, ?_, ?_, Nat.le_of_not_gt hf.short, ⟨_, rfl, ?_⟩⟩
  · simp only [Dhcp.Message.hwAddr, DhcpSpecFacts.msgOf, Dhcp.slice, List.length_take]
    omega
  · simp only [DhcpSpecFacts.msgOf]
    split
    · decide
    · exact (field_bound _ _).trans (by simp [Dhcp.slice, List.length_take])
  · simp only [DhcpSpecFacts.msgOf]
    split
    · decide
    · exact (field_bound _ _).trans (by simp [Dhcp.slice, List.length_take])
  · simp only [DhcpSpecFacts.instsOf, Dhcp.Work.instanceBytes_append, Dhcp.optionsOffset]
    have main := scan_bound (b.drop (Dhcp.optionsOffset + 4))
    simp only [List.length_drop, Dhcp.optionsOffset] at main
    have file := file_bound ha.file
    have sname := sname_bound ha.sname
    have long := hf.long
    simp only [Dhcp.optionsOffset] at long
    omega

/-- Octets in dynamically sized option values. Fixed-size values are
covered by the parameter slot count. -/
private def valueBytes : Dhcp.Value → Nat
  | .addrs xs => 4 * xs.length
  | .addrPairs xs => 8 * xs.length
  | .u16s xs => 2 * xs.length
  | .text xs | .opaque xs => xs.length
  | _ => 0

private theorem addrs_bound : ∀ b : Bytes, 4 * (Dhcp.addrsOf b).length ≤ b.length
  | a :: b :: c :: d :: rest => by
    have h := addrs_bound rest
    simp only [Dhcp.addrsOf, List.length_cons]
    omega
  | [] | [_] | [_, _] | [_, _, _] => by simp [Dhcp.addrsOf]

private theorem pairs_bound : ∀ xs : List Dhcp.IPv4,
    2 * (Dhcp.pairsOf xs).length ≤ xs.length
  | a :: b :: rest => by
    have h := pairs_bound rest
    simp only [Dhcp.pairsOf, List.length_cons]
    omega
  | [] | [_] => by simp [Dhcp.pairsOf]

private theorem u16s_bound : ∀ b : Bytes, 2 * (Dhcp.u16sOf b).length ≤ b.length
  | a :: b :: rest => by
    have h := u16s_bound rest
    simp only [Dhcp.u16sOf, List.length_cons]
    omega
  | [] | [_] => by simp [Dhcp.u16sOf]

private theorem nul_bound (b : Bytes) : (Dhcp.stripTrailingNul b).length ≤ b.length := by
  simpa only [Dhcp.stripTrailingNul, List.length_reverse] using
    (List.dropWhile_suffix (l := b.reverse) (· == 0)).length_le

private theorem value_bound {k : Dhcp.Kind} {b : Bytes} {v : Dhcp.Value}
    (h : k.decode b = some v) : valueBytes v ≤ b.length := by
  have ha := addrs_bound b
  have hp := pairs_bound (Dhcp.addrsOf b)
  have hu := u16s_bound b
  have hn := nul_bound b
  unfold Dhcp.Kind.decode at h
  split at h
  · cases h
  · cases k <;> simp only at h
    all_goals
      repeat' first | contradiction | (apply Option.some.inj at h; subst v) | split at h
    all_goals try (simp only [Option.map_eq_some_iff] at h; obtain ⟨_, _, rfl⟩ := h)
    all_goals simp only [valueBytes]
    all_goals omega

private theorem projectedValue_bound {w : Dhcp.Message} {c : UInt8} {v : Dhcp.Value}
    (h : w.value c = some v) : valueBytes v ≤ optionBytes (w.opts c) := by
  unfold Dhcp.Message.value at h
  split at h
  · rename_i bytes kind hb _
    simpa only [hb, optionBytes, Option.getD_some] using value_bound h
  · cases h

private def parameterBytes (p : Parameter) : Nat := 1 + valueBytes p.value.toWire

/-- Charge one slot per parameter, and all variable-size offer payloads,
in octets. Scalars of an offer and the bookkeeping of each slot have
fixed size. -/
def messageBytes (m : Message) : Nat :=
  m.hwAddr.length + m.serverName.length + m.bootFile.length +
    optionBytes m.clientId + optionBytes m.prl + optionBytes m.vendorClass +
    optionBytes m.diagnostic + (m.parameters.map parameterBytes).sum

private theorem sum_bounded {α : Type} (f : α → Nat) (bound : Nat) (xs : List α)
    (h : ∀ x ∈ xs, f x ≤ bound) : (xs.map f).sum ≤ xs.length * bound := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have hrest := ih (fun y hy => h y (by simp [hy]))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

private def parameterAt (m : Dhcp.Message) (i : Nat) : Option Parameter :=
  let c := UInt8.ofNat i
  if configurationCode c then ((m.value c).bind Interface.valueOfWire).map (Parameter.mk c)
  else none

private theorem parameter_bound {m : Dhcp.Message} {p : Parameter} {i : Nat}
    (hp : parameterAt m i = some p) :
    parameterBytes p ≤ 1 + optionBytes (m.opts (UInt8.ofNat i)) := by
  unfold parameterAt at hp
  dsimp only at hp
  split at hp
  · obtain ⟨_, hvalue, rfl⟩ := Option.map_eq_some_iff.mp hp
    obtain ⟨wire, hwv, hpv⟩ := Option.bind_eq_some_iff.mp hvalue
    unfold parameterBytes
    rw [Interface.valueOfWire_toWire hpv]
    exact Nat.add_le_add_left (projectedValue_bound hwv) 1
  · cases hp

private theorem parameter_sum_bound (m : Dhcp.Message) (indices : List Nat) :
    ((indices.filterMap (parameterAt m)).map parameterBytes).sum ≤
      indices.length + ((indices.map UInt8.ofNat).map (fun c => optionBytes (m.opts c))).sum := by
  induction indices with
  | nil => simp
  | cons i indices ih =>
    simp only [List.filterMap_cons, List.map_cons, List.sum_cons, List.length_cons]
    split
    · omega
    · rename_i p hp
      simp only [List.map_cons, List.sum_cons]
      have hv := parameter_bound hp
      omega

private theorem option_codes_nodup : ((List.range 256).map UInt8.ofNat).Nodup := by
  rw [List.Nodup, List.pairwise_map]
  apply List.Pairwise.imp_of_mem _ List.nodup_range
  intro i j hi hj hneq hcode
  have hi' := List.mem_range.mp hi
  have hj' := List.mem_range.mp hj
  have hv := congrArg UInt8.toNat hcode
  change i % 256 = j % 256 at hv
  rw [Nat.mod_eq_of_lt hi', Nat.mod_eq_of_lt hj'] at hv
  exact hneq hv

/-- At most 208 fixed-field octets, 256 parameter slots, and one UDP
payload's worth of bytes in each of the configuration and control
options. Within each group an option is charged once, even when its
on-wire value used multiple instances or overloaded fields. -/
def maxOfferBytes : Nat := 208 + 256 + 2 * 65507

/-- The UDP payload ceiling bounds the octets retained after projection. -/
theorem ofWire_bytes {b : Bytes} {rd : Dhcp.Reading} {m : Message}
    (hd : Dhcp.decode b = .ok rd) (hm : Interface.ofWire rd.msg = some m) :
    messageBytes m ≤ maxOfferBytes := by
  obtain ⟨hhw, hsn, hf, plen, insts, hopts, hinsts⟩ := decode_storage hd
  obtain ⟨msgType, _, hm⟩ := Option.map_eq_some_iff.mp hm
  subst m
  have hc := parameter_sum_bound rd.msg (List.range 256)
  rw [List.length_range] at hc
  have hraw : ((List.range 256).map UInt8.ofNat |>.map (fun c => optionBytes (rd.msg.opts c))).sum ≤ b.length := by
    rw [hopts]
    exact (collect_sum_bound insts option_codes_nodup).trans hinsts
  have hcontrols : optionBytes (rd.msg.opts 61) + optionBytes (rd.msg.opts 55) +
      optionBytes (rd.msg.opts 60) + optionBytes (rd.msg.opts 56) ≤ b.length := by
    have hc := (collect_sum_bound insts (show ([61, 55, 60, 56] : List UInt8).Nodup by decide)).trans hinsts
    rw [hopts]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hc
    omega
  have hdg : optionBytes (match rd.msg.value 56 with
      | some (.text s) => some s
      | _ => none) ≤ optionBytes (rd.msg.opts 56) := by
    split
    · rename_i payload h
      exact projectedValue_bound h
    · exact Nat.zero_le _
  change rd.msg.hwAddr.length + (Interface.fieldText rd.msg.sname).length +
    (Interface.fieldText rd.msg.file).length + optionBytes (rd.msg.opts 61) +
    optionBytes (rd.msg.opts 55) + optionBytes (rd.msg.opts 60) +
    optionBytes (match rd.msg.value 56 with
    | some (.text s) => some s
    | _ => none) + (((List.range 256).filterMap (parameterAt rd.msg)).map parameterBytes).sum ≤ _
  unfold maxOfferBytes
  omega

/-- An admitted network payload incurs the decoder-derived charge. -/
theorem received_bytes {b : Bytes} {m : Message} {dec : Dhcp.Interface.Decoder}
    (correct : Dhcp.DecoderCorrect dec) (rejectMismatch : Interface.RejectsOpMismatch dec)
    (h : Interface.receiveWith dec b = some m) :
    messageBytes m ≤ maxOfferBytes := by
  obtain ⟨w, ⟨rd, hd, rfl, _⟩, hm⟩ := (Interface.receiveWith_obligations correct rejectMismatch).1 b m h
  exact ofWire_bytes hd hm

/-- The variable-size storage charge for the collected offer table. -/
def offerBytes (s : ClientState) : Nat := (s.offers.map messageBytes).sum

/-- Every offer in a run driven by wire receives satisfies the decoder's
octet bound. Other actions, including application commands, may be
interleaved arbitrarily. -/
theorem offers_bounded {c : ClientConfig} {r : Entropy} {actions : List ClientAction}
    {observations : List ClientObservation} {s : ClientState}
    (run : ClientRun c r actions observations s)
    (fromWire : ∀ m, .receive m ∈ actions →
      ∃ b w, Interface.Deliverable b w ∧ Interface.ofWire w = some m) :
    offerBytes s ≤ c.offerCapacity * (maxOfferBytes) := by
  have bounded : ∀ m ∈ s.offers, messageBytes m ≤ maxOfferBytes := by
    induction run with
    | nil => simp
    | append _ step ih =>
      refine ClientProgress.transition_offer_property step (ih ?_) ?_
      · intro m hm
        exact fromWire m (List.mem_append_left _ hm)
      · intro m _ hr _ _
        obtain ⟨b, w, ⟨rd, hd, rfl, _⟩, hm⟩ := fromWire m (by simp [hr])
        exact ofWire_bytes hd hm
  exact (sum_bounded _ _ _ bounded).trans
    (Nat.mul_le_mul_right _ (ClientCapacity.offers_bounded run))

end DhcpEngineSpec.ClientOfferBytes
