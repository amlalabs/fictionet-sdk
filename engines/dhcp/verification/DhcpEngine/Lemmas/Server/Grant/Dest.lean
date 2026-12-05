import DhcpEngine.Lemmas.Server.Reply.Msg
import DhcpEngine.Lemmas.Server.Picks
import DhcpEngine.Effect.Values.ValidLoops
import DhcpEngine.Effect.Values.Address
import DhcpEncodeComplete
import DhcpEngine.Effect.Server.Route
import DhcpEngine.Effect.Server.Top.ParamsMax
import DhcpEngine.Effect.Server.Top.ParamsEmpty

section

/-! # The parameters a binding records (`receive::recorded`)

`recorded_spec`: the parameters `recorded` returns hold, in order, the
draft's options whose codes are configuration parameters (`cfgItems`), each
value in its own octets; so a binding made from them gives back every
configuration parameter the reply carries (`recorded_params`).
`draft_mask_spec`: `draft_mask` is the subnet mask the draft holds. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpServerView DhcpServerDraft DhcpServerEncode

namespace DhcpServerRecorded

/-- `select::config_param` is the spec's `isConfigParam`. -/
theorem config_param_spec (code : U8) :
    server.select.config_param code = ok (Dhcp.isConfigParam (oct code)) := by
  unfold server.select.config_param
  rw [DhcpEngineValues.configuration_code_spec, bind_ok]
  by_cases h58 : code = 58#u8
  · subst h58; rfl
  by_cases h59 : code = 59#u8
  · subst h59; rfl
  have h58' : ((⟨code.bv⟩ : UInt8) != 58) = true := by
    simp only [bne_iff_ne, ne_eq]
    exact fun h => h58 (DhcpServerReplyMsg.oct_inj (y := 58#u8) h)
  have h59' : ((⟨code.bv⟩ : UInt8) != 59) = true := by
    simp only [bne_iff_ne, ne_eq]
    exact fun h => h59 (DhcpServerReplyMsg.oct_inj (y := 59#u8) h)
  rw [h58', h59', Bool.and_true, Bool.and_true]
  change (if Dhcp.isConfigParam (oct code) = true then ok true
    else ok (decide (code = 58#u8) || decide (code = 59#u8))) = _
  cases Dhcp.isConfigParam (oct code)
  · simp [h58, h59]
  · rfl

/-- The options of a draft that a binding records. -/
def cfgItems (l : List (U8 × List U8)) : List (U8 × List U8) :=
  l.filter (fun x => Dhcp.isConfigParam (oct x.1))

/-- The parameters a `Params` holds, in order: each entry's code and value. -/
def storedItems (P : server.Params) : List (U8 × List U8) :=
  (P.entries.val.take P.count.val).map
    (fun e => (e.code, P.octets.val.slice e.start.val (e.start.val + e.length.val)))

/-- What `recorded_loop` keeps: the parameters recorded so far are the
configuration options of the first `i` draft entries, in the first `used`
octets. -/
structure RecInv (d : server.select.Draft) (P : server.Params) (used i : Usize) : Prop where
  count : P.count.val ≤ 154
  room : used.val ≤ 308
  items : storedItems P = cfgItems ((itemsOf d).take i.val)
  bounds : ∀ e ∈ P.entries.val.take P.count.val, e.start.val + e.length.val ≤ used.val

private theorem take_set_succ {α : Type} (l : List α) (i : Nat) (v : α) (h : i < l.length) :
    (l.set i v).take (i + 1) = l.take i ++ [v] := by
  apply List.ext_getElem
  · simp; omega
  · intro j h1 h2
    simp only [List.length_take, List.length_set] at h1
    by_cases hj : j < i
    · rw [List.getElem_append_left (by simp; omega)]
      simp only [List.getElem_take]
      rw [List.getElem_set_ne (by omega)]
    · have hji : j = i := by omega
      subst hji
      rw [List.getElem_append_right (by simp)]
      simp [List.getElem_take]

theorem items_take_succ (d : server.select.Draft) (hd : DraftOk d) (i : Nat) (hi : i < d.count.val) :
    (itemsOf d).take (i + 1) = (itemsOf d).take i ++
      [((d.entries.val[i]'(by simp; have := hd.count; omega)).code,
        d.values.val.slice (d.entries.val[i]'(by simp; have := hd.count; omega)).start.val
          ((d.entries.val[i]'(by simp; have := hd.count; omega)).start.val +
            (d.entries.val[i]'(by simp; have := hd.count; omega)).len.val))] := by
  have hl : i < (itemsOf d).length := by rw [itemsOf_length d hd]; exact hi
  rw [List.take_add_one, List.getElem?_eq_getElem hl]
  simp [itemsOf]

theorem take_count (d : server.select.Draft) (hd : DraftOk d) :
    (itemsOf d).take d.count.val = itemsOf d := by
  rw [List.take_of_length_le (by rw [itemsOf_length d hd])]

/-- `recorded_loop`: the parameters it returns are the draft's configuration
options. -/
theorem recorded_loop_spec (d : server.select.Draft) (hd : DraftOk d)
    (hlen : ∀ x ∈ itemsOf d, Dhcp.isConfigParam (oct x.1) = true → x.2.length ≤ 255) :
    ∀ n (P : server.Params) (used i : Usize), d.count.val - i.val = n → i.val ≤ d.count.val →
      RecInv d P used i → ∀ P', server.receive.recorded_loop d P used i = ok (some P') →
      P'.count.val ≤ 154 ∧
      (∀ e ∈ P'.entries.val.take P'.count.val, e.start.val + e.length.val ≤ 308) ∧
      storedItems P' = cfgItems (itemsOf d) := by
  have hmax := DhcpEncode.usize_max_ge_2_32
  have hdc := hd.count
  intro n
  induction n with
  | zero =>
    intro P used i hn hle hinv P' h
    rw [server.receive.recorded_loop] at h
    have : ¬ (i < d.count) := by change ¬ (i.val < d.count.val); omega
    simp only [this, ↓reduceIte, Result.ok.injEq, Option.some.injEq] at h
    subst h
    have hic : i.val = d.count.val := by omega
    refine ⟨hinv.count, fun e he => by have := hinv.bounds e he; have := hinv.room; omega, ?_⟩
    rw [hinv.items, hic, take_count d hd]
  | succ n ih =>
    intro P used i hn hle hinv P' h
    have hi : i.val < d.count.val := by omega
    rw [server.receive.recorded_loop] at h
    have hlt : i < d.count := hi
    simp only [hlt, ↓reduceIte] at h
    rw [DhcpEncode.array_idx d.entries i (by simp; omega), bind_ok, config_param_spec, bind_ok] at h
    set e := d.entries.val[i.val]'(by simp; omega) with he
    have hsucc := items_take_succ d hd i.val hi
    rw [← he] at hsucc
    have hmem : (e.code, d.values.val.slice e.start.val (e.start.val + e.len.val)) ∈ itemsOf d := by
      have : (e.code, d.values.val.slice e.start.val (e.start.val + e.len.val)) ∈
          (itemsOf d).take (i.val + 1) := by rw [hsucc]; simp
      exact List.mem_of_mem_take this
    have hbound : e.start.val + e.len.val ≤ d.used.val :=
      hd.bounds e (by
        have hil : i.val < (d.entries.val.take d.count.val).length := by simp; omega
        have := List.getElem_mem hil
        simpa [he] using this)
    have hroom := hd.room
    by_cases hcfg : Dhcp.isConfigParam (oct e.code) = true
    · simp only [hcfg, ↓reduceIte] at h
      have hpm : server.PARAMS_MAX.val = 154 := DhcpServerEffect.PARAMS_MAX_val
      by_cases hc : P.count.val < 154
      swap
      · have : P.count >= server.PARAMS_MAX := by
          change server.PARAMS_MAX.val ≤ P.count.val; omega
        simp only [this, ↓reduceIte] at h
        simp at h
      have h1 : ¬ (P.count >= server.PARAMS_MAX) := by
        change ¬ (server.PARAMS_MAX.val ≤ P.count.val); omega
      simp only [h1, ↓reduceIte] at h
      have hroom' := hinv.room
      have hpb : server.PARAM_BYTES_MAX.val = 308 := by simp [server.PARAM_BYTES_MAX]
      obtain ⟨i1, hi1, hi1v⟩ := Library.ok_of_spec (Usize.sub_spec
        (x := server.PARAM_BYTES_MAX) (y := used) (by rw [hpb]; omega))
      have hi1' : i1.val = 308 - used.val := by
        have := hi1v.1; rw [this, hpb]
      rw [hi1, bind_ok] at h
      by_cases hr : e.len.val ≤ 308 - used.val
      swap
      · have : e.len > i1 := by change i1.val < e.len.val; omega
        simp only [this, ↓reduceIte] at h
        simp at h
      have h2 : ¬ (e.len > i1) := by change ¬ (i1.val < e.len.val); omega
      simp only [h2, ↓reduceIte] at h
      have hl255 : e.len.val ≤ 255 := by
        have := hlen _ hmem hcfg
        simp only [List.slice, List.length_take, List.length_drop] at this
        have hvl := values_length d
        omega
      obtain ⟨i2, hi2, hi2v⟩ := Library.ok_of_spec (Usize.add_spec (x := used) (y := e.len)
        (by omega))
      rw [hi2, bind_ok] at h
      obtain ⟨⟨s, back⟩, hs, hsv⟩ := Library.ok_of_spec
        (Array.index_mut_SliceIndexRangeUsizeSlice.step P.octets
          { start := used, «end» := i2 }
          (by change used.val ≤ i2.val; omega) (by change i2.val ≤ (308#usize).val; simp; omega))
      obtain ⟨hsval, hslen, hback⟩ := hsv
      dsimp only at hsval hback
      rw [hs, DhcpServerDraft.bind_ok₂] at h
      obtain ⟨i3, hi3, hi3v⟩ := Library.ok_of_spec (Usize.add_spec (x := e.start) (y := e.len)
        (by omega))
      rw [hi3, bind_ok] at h
      obtain ⟨s1, hs1, hs1v⟩ := Library.ok_of_spec
        (Array.index_SliceIndexRangeUsizeSlice.step d.values { start := e.start, «end» := i3 }
          (by change e.start.val ≤ i3.val; omega)
          (by change i3.val ≤ (548#usize).val; simp; omega))
      rw [hs1, bind_ok] at h
      have hs1val : s1.val = d.values.val.slice e.start.val (e.start.val + e.len.val) := by
        rw [hs1v.1]; dsimp only; rw [hi3v]
      have hs1l : s1.val.length = e.len.val := by
        rw [hs1val]; simp only [List.slice, List.length_take, List.length_drop]
        have hvl := values_length d
        omega
      have hpl : P.octets.val.length = 308 := by simp
      have hcopy : core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1 = ok s1 :=
        DhcpEncode.copy_from_slice_ok s s1 (by
          rw [hsval, hs1l, List.slice, List.length_take, List.length_drop, hpl]
          omega)
      rw [hcopy, bind_ok] at h
      simp only [lift, bind_ok] at h
      have hc16 : (UScalar.cast .U16 used : U16).val = used.val := by
        rw [UScalar.cast_val_eq]; simp only [UScalarTy.numBits]; omega
      have hc8 : (UScalar.cast .U8 e.len : U8).val = e.len.val := by
        rw [UScalar.cast_val_eq]; simp only [UScalarTy.numBits]; omega
      -- the entry the code records
      generalize hU : Array.update P.entries P.count _ = U at h
      obtain ⟨st, hU, hst⟩ : ∃ st : server.Stored, Array.update P.entries P.count st = U ∧
          (st.code = e.code ∧ st.start = UScalar.cast .U16 used ∧
            st.length = UScalar.cast .U8 e.len) := ⟨_, hU, by exact ⟨rfl, rfl, rfl⟩⟩
      obtain ⟨hsc, hss, hsl⟩ := hst
      subst hU
      obtain ⟨a, ha, hav⟩ := DhcpEncode.array_update_ok P.entries P.count st
        (by change P.count.val < (154#usize).val; simp; omega)
      rw [ha, bind_ok] at h
      obtain ⟨i6, hi6, hi6v⟩ := Library.ok_of_spec (Usize.add_spec (x := P.count) (y := 1#usize)
        (by simp; omega))
      rw [hi6, bind_ok] at h
      obtain ⟨i7, hi7, hi7v⟩ := Library.ok_of_spec (Usize.add_spec (x := i) (y := 1#usize)
        (by simp; omega))
      rw [hi7, bind_ok] at h
      have hi6' : i6.val = P.count.val + 1 := by rw [hi6v]; simp
      have hi7' : i7.val = i.val + 1 := by rw [hi7v]; simp
      have hvals : (back s1).val = P.octets.val.take used.val ++ s1.val ++
          P.octets.val.drop (used.val + s1.val.length) := by
        rw [hback s1, DhcpEncode.setSlice_eq_append _ _ _ (by rw [hs1l, hpl]; omega)]
      have htake : a.val.take i6.val = P.entries.val.take P.count.val ++ [st] := by
        rw [hav, hi6', take_set_succ _ _ _ (by simp; omega)]
      refine ih _ i2 i7 (by omega) (by omega)
        ⟨by change i6.val ≤ 154; omega, by omega, ?_, ?_⟩ P' h
      · change ((a.val.take i6.val).map _) = _
        rw [htake, hi7', hsucc, cfgItems, List.filter_append, List.map_append]
        simp only [hsc, hss, hsl, List.filter_cons, List.filter_nil, hcfg, ↓reduceIte,
          List.map_cons, List.map_nil]
        rw [← cfgItems, ← hinv.items, storedItems]
        congr 1
        · apply List.map_congr_left
          intro x hx
          rw [hvals, DhcpEncode.slice_append_left _ _ _ _ _ (by omega)
            (by have := hinv.bounds x hx; omega)]
        · rw [hc16, hc8]
          simp only [List.cons.injEq, Prod.mk.injEq, true_and, and_true]
          rw [hvals, ← hs1l]
          have hmid := DhcpEncode.slice_append_mid (P.octets.val.take used.val) s1.val
            (P.octets.val.drop (used.val + s1.val.length))
          rw [List.length_take, Nat.min_eq_left (by omega)] at hmid
          rw [hmid, hs1l]
          exact hs1val
      · intro x hx
        change x ∈ a.val.take i6.val at hx
        rw [htake, List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · have := hinv.bounds x hx; omega
        · rw [hss, hsl, hc16, hc8]; omega
    · simp only [hcfg, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨i1, hi1, hi1v⟩ := Library.ok_of_spec (Usize.add_spec (x := i) (y := 1#usize)
        (by simp; omega))
      rw [hi1, bind_ok] at h
      have hi1' : i1.val = i.val + 1 := by rw [hi1v]; simp
      refine ih P used i1 (by omega) (by omega) ⟨hinv.count, hinv.room, ?_, hinv.bounds⟩ P' h
      rw [hinv.items, hi1', hsucc, cfgItems, cfgItems, List.filter_append]
      simp [hcfg]

/-- `recorded`: the draft's configuration options. -/
theorem recorded_spec (d : server.select.Draft) (hd : DraftOk d)
    (hlen : ∀ x ∈ itemsOf d, Dhcp.isConfigParam (oct x.1) = true → x.2.length ≤ 255)
    (P : server.Params) (h : server.receive.recorded d = ok (some P)) :
    P.count.val ≤ 154 ∧
      (∀ e ∈ P.entries.val.take P.count.val, e.start.val + e.length.val ≤ 308) ∧
      storedItems P = cfgItems (itemsOf d) := by
  unfold server.receive.recorded at h
  have h0 : server.Params.EMPTY.count.val = 0 := DhcpServerEffect.Params_EMPTY_count
  refine recorded_loop_spec d hd hlen _ _ 0#usize 0#usize rfl (by simp)
    ⟨by rw [h0]; omega, by simp, ?_, fun e he => by rw [h0] at he; simp at he⟩ P h
  simp [storedItems, cfgItems, h0]

/-- A binding made from recorded parameters gives back every configuration
parameter of the draft. -/
theorem recorded_params (P : server.Params) (l : List (U8 × List U8))
    (h : storedItems P = cfgItems l) (code : UInt8) (hc : Dhcp.isConfigParam code = true) :
    paramsOf P code = optsOf l code := by
  have h1 : paramsOf P code = optsOf (storedItems P) code := by
    unfold paramsOf optsOf storedItems
    rw [List.find?_map, Option.map_map]
    congr 1
    funext e
    simp [List.slice]
  rw [h1, h, cfgItems]
  unfold optsOf
  congr 1
  rw [List.find?_filter]
  congr 1
  funext x
  by_cases hx : oct x.1 = code
  · simp [hx, hc]
  · simp [hx]

/-- Recorded parameters hold configuration codes only. -/
theorem stored_codes (P : server.Params) (l : List (U8 × List U8))
    (h : storedItems P = cfgItems l) :
    ∀ e ∈ P.entries.val.take P.count.val, Dhcp.isConfigParam (oct e.code) = true := by
  intro e he
  have hm : (e.code, P.octets.val.slice e.start.val (e.start.val + e.length.val)) ∈
      cfgItems l := by
    rw [← h]
    exact List.mem_map.mpr ⟨e, he, rfl⟩
  exact (List.mem_filter.mp hm).2

end DhcpServerRecorded

end

section

/-! # The address and route of an offer or acknowledgement

`draft_mask_spec`: `draft_mask` is the subnet mask (option 1) the draft
holds, so on a conforming reply `usable` decides `ServerAddressMust`
(`address_must`). `destination_spec`: `reply::destination` routes a
DHCPOFFER or DHCPACK as RFC 2131 section 4.1 says (`ReplyDestOk`): to the
relay, to 'ciaddr', broadcast on the BROADCAST bit, else to the client's
hardware address and 'yiaddr', or broadcast when the link cannot unicast. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpServerView DhcpServerDraft DhcpServerEncode DhcpServerReplyMsg DhcpServerRoute

namespace DhcpServerGrantDest

/-! ## The subnet mask -/

theorem find_loop_spec (d : server.select.Draft) (hd : DraftOk d) (code : U8) :
    ∀ n (i : Usize), d.count.val - i.val = n → i.val ≤ d.count.val →
      server.select.Draft.find_loop d code i =
        ok ((((d.entries.val.take d.count.val).drop i.val).find? (fun e => e.code == code)).map
          (fun e => (e.start, e.len))) := by
  have hel : d.entries.val.length = 160 := by simp
  have hc := hd.count
  intro n
  induction n with
  | zero =>
    intro i hn hle
    rw [server.select.Draft.find_loop]
    have : ¬ (i < d.count) := by change ¬ (i.val < d.count.val); omega
    simp only [this, ↓reduceIte]
    rw [List.drop_eq_nil_of_le (by simp; omega)]
    rfl
  | succ n ih =>
    intro i hn hle
    have hi : i.val < d.count.val := by omega
    have hil : i.val < (d.entries.val.take d.count.val).length := by simp; omega
    rw [server.select.Draft.find_loop]
    have hlt : i < d.count := hi
    simp only [hlt, ↓reduceIte, DhcpEncode.array_idx d.entries i (by simp; omega), bind_ok]
    rw [List.drop_eq_getElem_cons hil, List.find?_cons]
    have hget : (d.entries.val.take d.count.val)[i.val] = d.entries.val[i.val] := by simp
    rw [hget]
    by_cases hce : d.entries.val[i.val].code = code
    · simp [hce]
    · have hf : (d.entries.val[i.val].code == code) = false := by simpa using hce
      simp only [hce, ↓reduceIte, hf]
      obtain ⟨i1, hi1, hi1v⟩ := DhcpServerReplyCfg.succ_ok i 160 (by omega) (by
        have := DhcpEncode.usize_max_ge_2_32; omega)
      rw [hi1, bind_ok, ih i1 (by omega) (by omega), hi1v]

/-- `draft_mask`: the mask the draft holds, when it is four octets. -/
theorem draft_mask_spec (d : server.select.Draft) (hd : DraftOk d) :
    ∃ o, server.receive.draft_mask d = ok o ∧
      (optsOf (itemsOf d) 1 = none → o = none) ∧
      (∀ v, optsOf (itemsOf d) 1 = some v → v.length = 4 → o.map ip = some (Dhcp.word32 v 0)) := by
  unfold server.receive.draft_mask server.select.Draft.find
  rw [find_loop_spec d hd 1#u8 _ 0#usize rfl (by simp), bind_ok]
  simp only [show (0#usize : Usize).val = 0 from rfl, List.drop_zero]
  have hopts : optsOf (itemsOf d) 1 =
      ((d.entries.val.take d.count.val).find? (fun e => e.code == 1#u8)).map
        (fun e => octs (d.values.val.slice e.start.val (e.start.val + e.len.val))) := by
    unfold optsOf itemsOf
    rw [List.find?_map, Option.map_map]
    have hc : ((fun p : U8 × List U8 => oct p.1 == (1 : UInt8)) ∘
        (fun e : dhcp.OptionEntry => (e.code, d.values.val.slice e.start.val
          (e.start.val + e.len.val)))) = (fun e => e.code == 1#u8) := by
      funext e
      simp only [Function.comp]
      exact DhcpServerPicks.oct_beq e.code 1#u8
    rw [hc]
    rfl
  cases hf : (d.entries.val.take d.count.val).find? (fun e => e.code == 1#u8) with
  | none =>
    refine ⟨none, rfl, fun _ => rfl, fun v hv _ => ?_⟩
    rw [hopts, hf] at hv; cases hv
  | some e =>
    have hmem := List.mem_of_find?_eq_some hf
    have hb := hd.bounds e hmem
    have hroom := hd.room
    have hvl := values_length d
    simp only [Option.map_some]
    show ∃ o, (if e.len = 4#usize then do
          let i ← e.start + 4#usize
          let s ← core.array.Array.index (core.ops.index.IndexSlice
            (core.slice.index.SliceIndexRangeUsizeSlice U8)) d.values { start := e.start, «end» := i }
          let i1 ← values.be32 s 0#usize
          ok (some i1)
        else ok none) = ok o ∧ _
    by_cases h4 : e.len = 4#usize
    · simp only [h4, ↓reduceIte]
      have h4' : e.len.val = 4 := by rw [h4]; rfl
      obtain ⟨i, hi, hiv⟩ := Library.ok_of_spec (Usize.add_spec (x := e.start) (y := 4#usize)
        (by have := DhcpEncode.usize_max_ge_2_32; scalar_tac))
      have hiv' : i.val = e.start.val + 4 := by rw [hiv]; rfl
      rw [hi, bind_ok]
      obtain ⟨s, hs, hsv⟩ := Library.ok_of_spec
        (Array.index_SliceIndexRangeUsizeSlice.step d.values { start := e.start, «end» := i }
          (by change e.start.val ≤ i.val; scalar_tac)
          (by change i.val ≤ (548#usize).val; simp; scalar_tac))
      rw [hs, bind_ok]
      have hsval : s.val = d.values.val.slice e.start.val (e.start.val + e.len.val) := by
        rw [hsv.1]; dsimp only; rw [hiv', h4']
      have hsl : s.val.length = 4 := by
        rw [hsval]; simp only [List.slice, List.length_take, List.length_drop]; omega
      obtain ⟨w, hw, hwv⟩ := DhcpEngineValues.values_be32_spec s 0#usize (by simp; omega)
      rw [hw, bind_ok]
      refine ⟨some w, rfl, ⟨(fun h => by rw [hopts, hf] at h; cases h), fun v hv _ => ?_⟩⟩
      rw [hopts, hf, Option.map_some, Option.some.injEq, ← hsval] at hv
      subst hv
      simp only [Option.map_some, Option.some.injEq]
      rw [show octs s.val = DhcpDecode.wire s from rfl, DhcpDecode.word32_wire s 0 (by omega), ip, hwv]
      rfl
    · simp only [h4, ↓reduceIte]
      refine ⟨none, rfl, ⟨fun _ => rfl, fun v hv hl => ?_⟩⟩
      exfalso
      rw [hopts, hf, Option.map_some, Option.some.injEq] at hv
      subst hv
      apply h4
      apply UScalar.eq_of_val_eq
      simp only [octs, List.length_map, List.slice, List.length_take, List.length_drop] at hl
      change e.len.val = 4
      omega

/-- `ServerAddressMust`: `usable` of the reply's address and mask. -/
theorem address_must (b : Dhcp.Bytes) (mm : Dhcp.Message) (hconf : Dhcp.Conforms b mm)
    (a : U32) (o : Option U32) (hy : mm.yiaddr = ip a)
    (hnone : mm.opts 1 = none → o = none)
    (hsome : ∀ v, mm.opts 1 = some v → v.length = 4 → o.map ip = some (Dhcp.word32 v 0))
    (h : usable a o = ok true) :
    Dhcp.usableAddress mm.yiaddr (mm.addrOpt 1) = true := by
  rw [DhcpEngineValues.usable_spec, Result.ok.injEq] at h
  have hmask : o.map ip = mm.addrOpt 1 := by
    cases ho : mm.opts 1 with
    | none =>
      rw [hnone ho]
      simp [Dhcp.Message.addrOpt, Dhcp.Message.value, ho]
    | some v =>
      obtain ⟨_, _, _, ⟨_, -, -, ⟨-, -, -, ⟨-, -, -, ⟨-, -, -, ⟨-, -, -, ⟨-, -, -, ⟨-, hk, -⟩⟩⟩⟩⟩⟩⟩⟩ :=
        DhcpEncode.conforms_extract b mm hconf
      have hdec := hk 1 (by decide) v .subnetMask ho rfl
      have hl : v.length = 4 := by
        by_contra hne
        simp [Dhcp.Kind.decode, Dhcp.Kind.lengthOk, hne] at hdec
      rw [hsome v ho hl]
      simp only [Dhcp.Message.addrOpt, Dhcp.Message.value, ho, show Dhcp.kindOf 1 =
        some .subnetMask from rfl]
      revert hdec
      simp only [Dhcp.Kind.decode, Dhcp.Kind.lengthOk, hl, beq_self_eq_true, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte]
      split
      · intro; rfl
      · intro h; cases h
  rw [hy, ← hmask]
  exact h

/-! ## The route -/

/-- `to_hardware`: to the client's hardware address. -/
theorem to_hardware_spec (own : U32) (r : server.request.Request) (y : U32)
    (hl : r.header.hlen.val ≤ 16) :
    ∃ d, server.reply.to_hardware own r y = ok d ∧
      ∃ a, DestIs d own y 68#u16 (.Hardware r.header.hlen a) ∧
        a.val.take r.header.hlen.val = r.chaddr.val.take r.header.hlen.val := by
  unfold server.reply.to_hardware
  simp only [lift, bind_ok]
  have hc : (UScalar.cast .Usize r.header.hlen : Usize).val = r.header.hlen.val := by
    rw [UScalar.cast_val_eq]
    have := DhcpEncode.usize_max_ge_2_32
    apply Nat.mod_eq_of_lt
    have := r.header.hlen.hBounds
    simp only [UScalarTy.numBits] at this ⊢
    have h2 : 2 ^ 8 ≤ 2 ^ System.Platform.numBits := Nat.pow_le_pow_right (by omega) (by
      rcases System.Platform.numBits_eq with h | h <;> omega)
    omega
  obtain ⟨⟨s, back⟩, hs, hsv⟩ := Library.ok_of_spec
    (Array.index_mut_SliceIndexRangeToUsizeSlice (Array.repeat 16#usize 0#u8)
      { «end» := UScalar.cast .Usize r.header.hlen } (by change _ ≤ (16#usize).val; rw [hc]; simp; omega))
  obtain ⟨hsval, hslen, hback⟩ := hsv
  dsimp only at hsval hslen
  rw [hs, DhcpServerDraft.bind_ok₂]
  simp only [Array.index_SliceIndexRangeToUsizeSlice]
  obtain ⟨s1, hs1, hs1v⟩ := Library.ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
      { «end» := UScalar.cast .Usize r.header.hlen } r.chaddr.to_slice
      (by change _ ≤ r.chaddr.to_slice.val.length; rw [hc]; simp; omega))
  rw [hs1, bind_ok]
  have hs1val : s1.val = r.chaddr.val.take r.header.hlen.val := by
    rw [hs1v.1]; dsimp only; rw [hc]; simp [List.slice, Array.to_slice]
  have hcopy : core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1 = ok s1 :=
    DhcpEncode.copy_from_slice_ok s s1 (by
      rw [hsval, hs1val, hc]; simp [List.slice])
  rw [hcopy, bind_ok]
  refine ⟨_, rfl, ?_⟩
  refine ⟨back s1, { source := rfl, destination := rfl, port := rfl, link := rfl }, ?_⟩
  have hb := hback s1
  have hl1 : s1.val.length = r.header.hlen.val := by rw [hs1val]; simp; omega
  rw [hb, DhcpEncode.setSlice_eq_append _ _ _ (by rw [hl1]; simp; omega), List.take_zero,
    List.nil_append, List.take_append_of_le_length (by rw [hl1]), hs1val, List.take_take,
    Nat.min_self]

/-- `reply::destination` of a DHCPOFFER or DHCPACK meets `ReplyDestOk`. -/
theorem destination_spec (c : server.config.Config) (r : server.request.Request)
    (answer : server.reply.Answer) (y own : U32) (m mm : Dhcp.Message) (s : Dhcp.ServerSend)
    {j : List U8} (hreq : DhcpServerStep.ReqOf r m j) (hs : s = .offer m ∨ s = .ackRequest m)
    (hans : answer = .Offer ∨ answer = .Ack) (hy : mm.yiaddr = ip y) :
    ∃ dst, server.reply.destination c r answer y own = ok dst ∧ dst.source = own ∧
      Dhcp.ReplyDestOk (specCfg c).canUnicast s mm (destOf dst) := by
  have hdest : ∀ dst : server.Dest,
      (if m.giaddr ≠ 0 then
        (destOf dst).dstIp = m.giaddr ∧ (destOf dst).dstPort = Dhcp.serverPort ∧
          (destOf dst).linkBroadcast = false
      else if m.ciaddr ≠ 0 then
        (destOf dst).dstIp = m.ciaddr ∧ (destOf dst).dstPort = Dhcp.clientPort ∧
          (destOf dst).linkBroadcast = false
      else if m.broadcast = true then
        (destOf dst).dstIp = Dhcp.limitedBroadcast ∧ (destOf dst).linkBroadcast = true ∧
          (destOf dst).dstPort = Dhcp.clientPort
      else ((destOf dst).dstIp = mm.yiaddr ∧ (destOf dst).linkBroadcast = false ∧
          (destOf dst).linkDst = some m.hwAddr ∧ (destOf dst).dstPort = Dhcp.clientPort) ∨
        ((specCfg c).canUnicast mm.yiaddr m.hwAddr = false ∧
          Dhcp.legalBroadcast none (destOf dst).dstIp = true ∧
          (destOf dst).linkBroadcast = true ∧ (destOf dst).dstPort = Dhcp.clientPort)) →
      Dhcp.ReplyDestOk (specCfg c).canUnicast s mm (destOf dst) := by
    intro dst hok
    rcases hs with rfl | rfl <;> exact hok
  have hg : (m.giaddr ≠ 0) ↔ r.header.giaddr ≠ 0#u32 := by rw [hreq.giaddr, ne_eq, ip_eq_zero]
  have hci : (m.ciaddr ≠ 0) ↔ r.header.ciaddr ≠ 0#u32 := by rw [hreq.ciaddr, ne_eq, ip_eq_zero]
  obtain ⟨bd, hb0, hbi⟩ := broadcast_is own
  have hbc : (destOf bd).dstIp = Dhcp.limitedBroadcast := by
    simp only [destOf, hbi.destination, ip, server.reply.BROADCAST, Dhcp.limitedBroadcast]
    decide
  have hbl : (destOf bd).linkBroadcast = true := by simp only [destOf, hbi.link]
  have hbp : (destOf bd).dstPort = Dhcp.clientPort := by
    simp only [destOf, hbi.port]; rfl
  unfold server.reply.destination
  rcases hans with rfl | rfl <;>
  · simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
    by_cases h1 : r.header.giaddr != 0#u32
    · simp only [h1, ↓reduceIte]
      refine ⟨_, rfl, rfl, hdest _ ?_⟩
      have : m.giaddr ≠ 0 := hg.2 (by simpa using h1)
      simp only [this, ne_eq, not_false_eq_true, ↓reduceIte]
      refine ⟨by simp [destOf, hreq.giaddr], rfl, rfl⟩
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      have hg0 : ¬ (m.giaddr ≠ 0) := fun h => h1 (by simpa using hg.1 h)
      by_cases h2 : r.header.ciaddr != 0#u32
      · simp only [h2, ↓reduceIte, server.reply.to_client]
        refine ⟨_, rfl, rfl, hdest _ ?_⟩
        have : m.ciaddr ≠ 0 := hci.2 (by simpa using h2)
        simp only [hg0, this, ne_eq, not_false_eq_true, ↓reduceIte]
        refine ⟨by simp [destOf, hreq.ciaddr], rfl, rfl⟩
      · simp only [h2, Bool.false_eq_true, ↓reduceIte]
        have hc0 : ¬ (m.ciaddr ≠ 0) := fun h => h2 (by simpa using hci.1 h)
        simp only [server.request.Request.broadcast, bind_ok]
        by_cases h3 : r.header.flags >= 32768#u16
        · simp only [h3, decide_true, ↓reduceIte, hb0]
          refine ⟨_, rfl, hbi.source, hdest _ ?_⟩
          have : m.broadcast = true := by
            rw [hreq.broadcast]; simpa using (UScalar.le_equiv _ _).1 h3
          simp only [hg0, hc0, this, ↓reduceIte]
          exact ⟨hbc, hbl, hbp⟩
        · simp only [h3, decide_false, Bool.false_eq_true, ↓reduceIte]
          have hbr : ¬ (m.broadcast = true) := by
            rw [hreq.broadcast]
            simpa using fun h => h3 ((UScalar.le_equiv _ _).2 h)
          by_cases h6 : r.header.hlen != 6#u8
          · -- 'hlen' other than 6: no hardware address to unicast to
            simp only [h6, ↓reduceIte, hb0]
            refine ⟨_, rfl, hbi.source, hdest _ ?_⟩
            simp only [hg0, hc0, hbr, ↓reduceIte, Bool.false_eq_true]
            right
            have hne : r.header.hlen.val ≠ 6 := fun h => by
              have : r.header.hlen = 6#u8 := UScalar.eq_of_val_eq h
              simp [this] at h6
            have hwl : m.hwAddr.length = r.header.hlen.val := by
              have hl := r.chaddr.property
              have hle := hreq.hlenLe
              simp [Dhcp.Message.hwAddr, hreq.chaddr, hreq.hlen, octs, oct]
              omega
            refine ⟨?_, by rw [hbc]; decide, hbl, hbp⟩
            simp only [specCfg]
            cases c.unicast <;> simp [hwl, hne]
          simp only [h6, Bool.false_eq_true, ↓reduceIte]
          cases hu : c.unicast with
          | Possible =>
            obtain ⟨hwd, ha, hhw⟩ := to_hardware_spec own r y hreq.hlenLe
            obtain ⟨a, hdi, hav⟩ := hhw
            simp only [ha]
            refine ⟨_, rfl, hdi.source, hdest _ ?_⟩
            simp only [hg0, hc0, hbr, ↓reduceIte, Bool.false_eq_true]
            left
            refine ⟨by simp [destOf, hdi.destination, hy], by simp [destOf, hdi.link], ?_,
              by simp only [destOf, hdi.port]; rfl⟩
            simp only [destOf, hdi.link, Dhcp.Message.hwAddr, hreq.chaddr, hreq.hlen, octs,
              Option.some.injEq]
            rw [← List.map_take, hav]
            rfl
          | Impossible =>
            simp only [hb0]
            refine ⟨_, rfl, hbi.source, hdest _ ?_⟩
            simp only [hg0, hc0, hbr, ↓reduceIte, Bool.false_eq_true]
            right
            refine ⟨by simp [specCfg, hu], by rw [hbc]; decide, hbl, hbp⟩

end DhcpServerGrantDest

end
