import RfcAcceptance
import DnsFraming
import DnsName
import DnsTail
import DnsChars
import DnsNameRun
import DnsData
import DnsMessage
import DnsRows
import Dns.Facts.Satisfiable
import DnsEncoder
import DnsEncRows

/-! # DNS: the RFC acceptance test

The top theorems of `crates/protocols/dns/verification`, each checked by
`#rfc_acceptance` against `rfc/dns` (`DnsProtoSpec`): a witness that meets
its hypotheses, and a refutation with one translated function broken, on
one concrete input the RFC spec decides. The coverage list at the end names
every rule of `DnsProtoSpec`: first the codec's (framing, the header, EDNS
options, then the message decoder and encoder), each with the theorem that
covers it or "not covered", then the rules of the engines, resolvers,
caches, zones and transports that use the codec, which no codec theorem
covers. -/

open Aeneas Aeneas.Std Result fictionet_proto_dns

namespace DnsAcceptance

set_option linter.unusedSimpArgs false

/-! ## Values for the witnesses and the refutations -/

/-- A slice of the given octets. -/
def sl (l : List U8) (h : l.length ≤ Usize.max) : Slice U8 :=
  ⟨_, Aeneas.Data.ListN.ListN.fromList l, h⟩

@[simp] theorem sl_val (l : List U8) (h : l.length ≤ Usize.max) : (sl l h).val = l := by
  simp only [sl, Slice.val, Aeneas.Data.ListN.ListN.from_to_inverse]

/-- The empty slice. -/
def none0 : Slice U8 := sl [] (by simp)

/-- Two zero octets: a frame holding the empty message, or room for one. -/
def zero2 : Slice U8 := sl [0#u8, 0#u8] (by simp; scalar_tac)

/-- Four zero octets: an EDNS option with code 0 and no data. -/
def zero4 : Slice U8 := sl [0#u8, 0#u8, 0#u8, 0#u8] (by simp; scalar_tac)

/-- Twelve zero octets: a header. -/
def zero12 : Slice U8 :=
  sl [0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8]
    (by simp; scalar_tac)

/-- The empty message. -/
def empty : dns_framing.StreamMessage := { message := none0 }

/-! ## TCP framing (RFC 1035 4.2.2, RFC 7766 8) -/

#rfc_acceptance DnsFraming.parse_deframe
  (witness := ⟨none0, trivial⟩)
  (mutant dns_framing.StreamMessage.parse := fun _ => ok none)
  (refutes := by
    intro h
    obtain ⟨r, hr, hv, -⟩ := h zero2
    rw [ok.injEq] at hr
    subst hr
    simp [zero2, Dns.readFrame, Dns.be16, Dns.slice, Dns.beNat] at hv)
  (pin := 15604328370520734914)

#rfc_acceptance DnsFraming.write_tcpFrame
  (witness := ⟨empty, zero2, trivial⟩)
  (mutant dns_framing.StreamMessage.write_to_prefix := fun _ out => ok (.Err .Cut, out))
  (refutes := by
    intro h
    obtain ⟨r, out', hw, hok, -, -⟩ := h empty zero2
    simp only [ok.injEq, Prod.mk.injEq] at hw
    obtain ⟨rfl, rfl⟩ := hw
    obtain ⟨n, hn, -⟩ := hok (by simp [empty, none0, Slice.length])
      (by simp [empty, none0, zero2, Slice.length])
    cases hn)
  (pin := 8339476474748586287)

#rfc_acceptance DnsFraming.write_frameOf
  (witness := ⟨empty, zero2, trivial⟩)
  (mutant dns_framing.StreamMessage.write_to_prefix := fun _ out => ok (.Err .Size, out))
  (refutes := by
    intro h
    obtain ⟨r, out', hw, hm⟩ := h empty zero2
    simp only [ok.injEq, Prod.mk.injEq] at hw
    obtain ⟨rfl, rfl⟩ := hw
    simp only [empty, none0, sl_val, List.map_nil, Dns.frameOf, List.length_nil] at hm
    obtain ⟨hok, -⟩ := hm
    obtain ⟨n, hn, -⟩ := hok (by simp [Dns.tcpFrame, zero2, Slice.length])
    cases hn)
  (pin := 13351980586906003643)

#rfc_acceptance DnsFraming.write_parse
  (witness := ⟨empty, zero2, by simp [empty, none0, Slice.length],
    by simp [empty, none0, zero2, Slice.length], trivial⟩)
  (mutant dns_framing.StreamMessage.write_to_prefix := fun _ out => ok (.Err .Cut, out))
  (refutes := by
    intro h
    obtain ⟨n, out', hw, -⟩ := h empty zero2 (by simp [empty, none0, Slice.length])
      (by simp [empty, none0, zero2, Slice.length])
    simp at hw)
  (pin := 18178366544922230055)

/-! ## Per-rule rows: writes and frames on a TCP stream (RFC 7766 6.2.1.1, 8) -/

#rfc_acceptance DnsRows.write_tcpWrites
  (witness := ⟨empty, zero2, by simp [empty, none0, Slice.length],
    by simp [empty, none0, zero2, Slice.length], trivial⟩)
  (mutant dns_framing.StreamMessage.write_to_prefix := fun _ out => ok (.Err .Cut, out))
  (refutes := by
    intro h
    obtain ⟨n, out', hw, -⟩ := h empty zero2 (by simp [empty, none0, Slice.length])
      (by simp [empty, none0, zero2, Slice.length])
    simp at hw)
  (pin := 3216916044131884644)

#rfc_acceptance DnsRows.parse_pipelined
  (witness := ⟨none0, trivial⟩)
  (mutant dns_framing.StreamMessage.parse := fun _ => ok none)
  (refutes := by
    intro h
    obtain ⟨handled, rest, hf, hh, -⟩ := h zero2
    have hfold_step : ∀ (f : (List (Slice U8) × Slice U8 × Bool) → Nat → Result _)
        (st st' : _) (a : Nat) (tl : List Nat),
        f st a = ok st' →
        (∀ s x, s.2.2 = true → f s x = ok s) →
        st'.2.2 = true →
        List.foldlM f st (a :: tl) = ok st' := by
      intro f st st' a tl hfa hstop hdone
      rw [List.foldlM_cons, hfa, bind_tc_ok]
      induction tl with
      | nil => rfl
      | cons hd tl' ih =>
        rw [List.foldlM_cons, hstop st' hd hdone, bind_tc_ok]
        exact ih
    have hl : zero2.val.length + 1 = 3 := by simp [zero2, sl_val]
    rw [hl, show List.range 3 = [0, 1, 2] by decide] at hf
    rw [hfold_step _ ([], zero2, false) ([], zero2, true) 0 [1, 2]
      (by simp [zero2, sl_val]) (fun s _ hs => by simp [hs]) rfl] at hf
    simp only [ok.injEq, Prod.mk.injEq] at hf
    obtain ⟨rfl, -⟩ := hf
    simp [zero2, sl_val, Dns.PipelinedQueriesHandled, Dns.deframe, Dns.be16, Dns.slice,
      Dns.beNat] at hh)
  (pin := 1300770248123073949)

/-! ## EDNS options (RFC 6891 6.1.2) -/

#rfc_acceptance DnsFraming.options_step
  (witness := trivial)
  (mutant dns_options.EdnsOption.Insts.Fictionet_pzReadAError.read :=
    fun _ => ok (.Err .Length))
  (refutes := by
    intro h
    obtain ⟨r, it', hn, hd⟩ := h.2 [] [] { rest := zero4, item := () }
    unfold fictionet_pz.Items.Insts.CoreIterTraitsIteratorIteratorResult.next at hn
    simp [zero4, core.slice.Slice.is_empty, Slice.length, core.slice.Slice.split_at,
      Slice.len] at hn
    obtain ⟨rfl, -⟩ := hn
    rw [Dns.decodeOptions] at hd
    simp [zero4, Dns.be16, Dns.slice, Dns.beNat] at hd
    rw [Dns.decodeOptions] at hd
    simp at hd)
  (pin := 7722806655763463107)

#rfc_acceptance DnsFraming.option_header_decodes
  (witness := ⟨{ code := 0#u16, data := none0 }, [], [], [], trivial⟩)
  (mutant dns_options.EdnsOption.header := fun _ => ok (.Err .Length))
  (refutes := by
    intro h
    obtain ⟨r, hr, hok, -⟩ := h { code := 0#u16, data := none0 } [] [] []
    rw [ok.injEq] at hr
    subst hr
    obtain ⟨_, hh, -⟩ := hok (by simp [none0, Slice.length])
    cases hh)
  (pin := 10684323991325569661)

/-! ## The header (RFC 1035 4.1.1) -/

#rfc_acceptance DnsFraming.header_read
  (witness := ⟨none0, trivial⟩)
  (mutant dns_message.Header.Insts.Fictionet_pzFromBytes.read_from_prefix :=
    fun _ => ok (.Err ()))
  (refutes := by
    intro h
    obtain ⟨r, hr, -, hok⟩ := h zero12
    rw [ok.injEq] at hr
    subst hr
    obtain ⟨_, _, hh, -⟩ := hok (by simp [zero12, Slice.length])
    cases hh)
  (pin := 3585303574685977033)

/-! ## Name fields (RFC 1035 3.1, 4.1.4; RFC 3597 4) -/

/-- No prior occurrences: every suffix length zero. -/
def zeros : Std.Array U8 16384#usize :=
  Std.Array.make 16384#usize (List.replicate 16384 0#u8) (by simp only [List.length_replicate]; rfl)

/-- Rows for the label positions of a field. -/
def rows : Std.Array (U16 × U8) 128#usize :=
  Std.Array.make 128#usize (List.replicate 128 (0#u16, 0#u8)) (by simp only [List.length_replicate]; rfl)

theorem zeros_val : zeros.val = List.replicate 16384 0#u8 := by
  unfold zeros; exact Array.make_val _ _ _

theorem zeros_rep : ∀ k < 16384, (zeros.val[k]!).val =
    match List.lookup k ([] : Dns.Table) with | some n => Dns.Name.wireLength n | none => 0 := by
  intro k hk
  rw [zeros_val, List.getElem!_eq_getElem?_getD, List.getElem?_replicate]
  simp only [hk, decide_true, ↓reduceIte, Option.getD_some, List.lookup]
  rfl

/-- A header's twelve zero octets, then a length octet of an extended label
type (0x40, RFC 6891 5), at offset 12. -/
def extLabel : List U8 :=
  [0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 64#u8]

theorem extLabel_refused (t : Dns.Table) : ∃ err,
    Dns.decodeName (List.map (fun b : U8 => UInt8.ofBitVec b.bv) extLabel) t 13 12 = .error err := by
  rw [DnsName.decodeName_eq]
  obtain ⟨err, h⟩ := DnsName.rl_ext (List.map (fun b : U8 => UInt8.ofBitVec b.bv) extLabel) t 13 12 64
    (by decide) (by simp [Dns.octet, extLabel]; rfl) (by decide) (by decide)
  exact ⟨err, by rw [h]⟩

#rfc_acceptance DnsName.name_field
  (witness := ⟨[], 0#usize, 0, [], zeros, rows, zeros_rep, by simp, le_refl _, by simp, trivial⟩)
  (mutant dns_message.NameScan.byte := fun s _ _ L B => ok ({ s with result := .Ok true }, L, B))
  (refutes := by
    intro h
    obtain ⟨s0, hs0, st, hf, hd⟩ := h extLabel 12#usize 13 [] zeros rows zeros_rep (by simp)
      (by simp [extLabel]) (by scalar_tac)
    simp only [DnsName.nameScan_new_eq, ok.injEq] at hs0
    subst hs0
    obtain ⟨err, herr⟩ := extLabel_refused []
    simp only [show (12#usize).val = 12 from rfl] at hd
    rw [herr] at hd
    obtain ⟨o', ho', -⟩ := DnsName.usize_succ 12#usize (by scalar_tac)
    simp [extLabel, List.foldlM, ho'] at hf
    subst hf
    exact hd rfl)
  (pin := 11175484442034366590)

#rfc_acceptance DnsName.name_field_literal
  (witness := ⟨[], 0#usize, 0, [], zeros, rows, zeros_rep, by simp, le_refl _, by simp, trivial⟩)
  (mutant dns_message.NameScan.byte := fun s _ _ L B => ok ({ s with result := .Ok true }, L, B))
  (refutes := by
    intro h
    obtain ⟨s0, hs0, st, hf, hd⟩ := h extLabel 12#usize 13 [] zeros rows zeros_rep (by simp)
      (by simp [extLabel]) (by scalar_tac)
    simp only [DnsName.nameScan_new_eq, ok.injEq] at hs0
    subst hs0
    obtain ⟨err, herr⟩ := extLabel_refused []
    simp only [show (12#usize).val = 12 from rfl] at hd
    rw [herr] at hd
    obtain ⟨o', ho', -⟩ := DnsName.usize_succ 12#usize (by scalar_tac)
    simp [extLabel, List.foldlM, ho'] at hf
    subst hf
    exact hd rfl)
  (pin := 17533664684353224868)

/-! ## Name fields through the reader's loop, `NameScan::run` -/

/-- The octet after `extLabel`'s header: its one octet of name field. -/
def ext1 : Slice U8 := sl [64#u8] (by simp; scalar_tac)

#rfc_acceptance DnsNameRun.name_run
  (witness := ⟨[], 0#usize, 0, [], zeros, rows, zeros_rep, by simp, le_refl _, by simp, none0,
    by simp [none0], trivial⟩)
  (mutant dns_message.NameScan.run := fun s _ _ L B => ok (0#usize, { s with result := .Ok true }, L, B))
  (refutes := by
    intro h
    obtain ⟨s0, -, t, s, L', B', hrun, hd⟩ := h extLabel 12#usize 13 [] zeros rows zeros_rep
      (by simp) (by simp [extLabel]) (by scalar_tac) ext1 (by simp [ext1, extLabel])
    obtain ⟨err, herr⟩ := extLabel_refused []
    simp only [show (12#usize).val = 12 from rfl] at hd
    rw [herr] at hd
    simp only [ok.injEq, Prod.mk.injEq] at hrun
    obtain ⟨-, hs, -, -⟩ := hrun
    subst hs
    exact hd rfl)
  (pin := 2000663989827761973)

#rfc_acceptance DnsNameRun.name_run_literal
  (witness := ⟨[], 0#usize, 0, [], zeros, rows, zeros_rep, by simp, le_refl _, by simp, none0,
    by simp [none0], trivial⟩)
  (mutant dns_message.NameScan.run := fun s _ _ L B => ok (0#usize, { s with result := .Ok true }, L, B))
  (refutes := by
    intro h
    obtain ⟨s0, -, t, s, L', B', hrun, hd⟩ := h extLabel 12#usize 13 [] zeros rows zeros_rep
      (by simp) (by simp [extLabel]) (by scalar_tac) ext1 (by simp [ext1, extLabel])
    obtain ⟨err, herr⟩ := extLabel_refused []
    simp only [show (12#usize).val = 12 from rfl] at hd
    rw [herr] at hd
    simp only [ok.injEq, Prod.mk.injEq] at hrun
    obtain ⟨-, hs, -, -⟩ := hrun
    subst hs
    exact hd rfl)
  (pin := 1457769455014425702)

#rfc_acceptance DnsNameRun.name_run_valid
  (witness := ⟨[], 0#usize, 0, [], zeros, rows, zeros_rep, by simp, by simp, le_refl _, by simp,
    none0, by simp [none0], trivial⟩)
  (mutant dns_message.NameScan.run := fun s _ _ L B => ok (0#usize, { s with result := .Ok true }, L, B))
  (refutes := by
    intro h
    obtain ⟨s0, -, t, s, L', B', hrun, hd⟩ := h extLabel 12#usize 13 [] zeros rows zeros_rep
      (by simp) (by simp) (by simp [extLabel]) (by scalar_tac) ext1 (by simp [ext1, extLabel])
    obtain ⟨err, herr⟩ := extLabel_refused []
    simp only [ok.injEq, Prod.mk.injEq] at hrun
    obtain ⟨-, hs, -, -⟩ := hrun
    subst hs
    obtain ⟨n, e, tbl', hdec, -⟩ := hd rfl
    simp only [show (12#usize).val = 12 from rfl] at hdec
    rw [herr] at hdec
    cases hdec)
  (pin := 17814626079937711630)

/-! ## RDATA tails (RFC 4034 4.1.2, RFC 9460 2.2) -/

/-- One window: number 0, one octet of bit map, type 7 set. -/
def oneWindow : List U8 := [0#u8, 1#u8, 1#u8]

#rfc_acceptance DnsTail.bitmaps_rfc
  (witness := ⟨[], [], 0, [], rfl, trivial⟩)
  (mutant dns_message.TailRule.byte := fun t _ => ok (.Ok (), t))
  (refutes := by
    intro h
    obtain ⟨t0, ht0, fin, hf, hiff⟩ :=
      h oneWindow (List.map (fun b : U8 => UInt8.ofBitVec b.bv) oneWindow) 0 [] (by simp)
    simp only [DnsTail.tailRule_new_eq, ok.injEq] at ht0
    subst ht0
    simp [oneWindow, List.foldlM] at hf
    subst hf
    have hspec : Dns.typeBitmaps (List.map (fun b : U8 => UInt8.ofBitVec b.bv) oneWindow) 3 0 =
        true := by
      rw [Dns.typeBitmaps]
      simp only [oneWindow, List.map_cons, List.map_nil, List.length_cons, List.length_nil]
      rw [Dns.typeBitmaps]
      decide
    obtain ⟨t, ht, hfin⟩ := hiff.mpr ⟨by simp [oneWindow], by simpa [oneWindow] using hspec⟩
    simp only [core.result.Result.Ok.injEq] at ht
    subst ht
    simp [DnsTail.tailRule_finish_eq, DnsTail.bitmaps_whole_eq, DnsTail.whole_eq] at hfin)
  (pin := 4688265023609671284)

/-- One parameter: key 1, length 0, no value. -/
def oneParam : List U8 := [0#u8, 1#u8, 0#u8, 0#u8]

#rfc_acceptance DnsTail.svc_params_rfc
  (witness := ⟨[], [], 0, [], rfl, trivial⟩)
  (mutant dns_message.TailRule.byte := fun _ _ => ok (.Err .Rdata, .Rest))
  (refutes := by
    intro h
    obtain ⟨t0, ht0, fin, hf, hiff⟩ :=
      h oneParam (List.map (fun b : U8 => UInt8.ofBitVec b.bv) oneParam) 0 [] (by simp)
    simp only [DnsTail.tailRule_new_eq, ok.injEq] at ht0
    subst ht0
    simp [oneParam, List.foldlM] at hf
    subst hf
    have hspec : Dns.svcParams (List.map (fun b : U8 => UInt8.ofBitVec b.bv) oneParam) 4 0 =
        true := by
      rw [Dns.svcParams]
      simp only [oneParam, List.map_cons, List.map_nil, List.length_cons, List.length_nil]
      rw [Dns.svcParams]
      decide
    obtain ⟨t, ht, -⟩ := hiff.mpr (by simpa [oneParam] using hspec)
    cases ht)
  (pin := 13060103050537542440)

/-! ## Character-strings (RFC 1035 3.3.2, 3.3.14) -/

/-- RDATA of empty character-strings: one, or two. -/
def oneEmpty : List U8 := [0#u8]
def twoEmpty : List U8 := [0#u8, 0#u8]

theorem txt_one : ∃ v, Dns.decodeRData (List.map (fun b : U8 => UInt8.ofBitVec b.bv) oneEmpty) false []
    (Dns.rdataFormat 16 0) 0 (0 + oneEmpty.length) = .ok v := by
  rw [DnsChars.fmt_txt, DnsChars.rdata_txt]
  refine ⟨by simp [oneEmpty], [[]], ?_⟩
  rw [DnsChars.dcs_eq]
  simp only [oneEmpty, List.map_cons, List.map_nil, List.length_cons, List.length_nil]
  rw [ite_eq_left (by decide), ite_eq_left (by decide), DnsChars.dcs_eq, ite_eq_right (by decide)]
  rfl

theorem hinfo_two : ∃ v, Dns.decodeRData (List.map (fun b : U8 => UInt8.ofBitVec b.bv) twoEmpty) false []
    (Dns.rdataFormat 13 0) 0 (0 + twoEmpty.length) = .ok v := by
  rw [DnsChars.fmt_hinfo, DnsChars.rdata_hinfo, ← DnsChars.two_strings]
  refine ⟨[[], []], ?_, rfl⟩
  rw [DnsChars.dcs_eq]
  simp only [twoEmpty, List.map_cons, List.map_nil, List.length_cons, List.length_nil]
  rw [ite_eq_left (by decide), ite_eq_left (by decide), DnsChars.dcs_eq, ite_eq_left (by decide),
    ite_eq_left (by decide), DnsChars.dcs_eq, ite_eq_right (by decide)]
  rfl

#rfc_acceptance DnsChars.txt_rfc
  (witness := ⟨[], [], 0, [], rfl, 0#u16, 0#usize, 0#usize, zeros, rows, false, [], by scalar_tac,
    by simp, trivial⟩)
  (mutant dns_message.DataRule.byte := fun _ _ _ L B => ok (.Failed .Rdata, L, B))
  (refutes := by
    intro h
    obtain ⟨rule, -, st, hf, hiff⟩ := h oneEmpty (List.map (fun b : U8 => UInt8.ofBitVec b.bv) oneEmpty)
      0 [] (by simp) 0#u16 0#usize 0#usize zeros rows false [] (by simp [oneEmpty]; scalar_tac)
      (by simp [oneEmpty]; scalar_tac)
    obtain ⟨o', ho', -⟩ := DnsName.usize_succ 0#usize (by scalar_tac)
    simp [oneEmpty, List.foldlM, ho'] at hf
    subst hf
    have := hiff.mpr txt_one
    simp [DnsChars.dataRule_finish_eq] at this)
  (pin := 1414512902245906872)

#rfc_acceptance DnsChars.hinfo_rfc
  (witness := ⟨[], [], 0, [], rfl, 0#u16, 0#usize, 0#usize, zeros, rows, false, [], by scalar_tac,
    by simp, trivial⟩)
  (mutant dns_message.DataRule.byte := fun _ _ _ L B => ok (.Failed .Rdata, L, B))
  (refutes := by
    intro h
    obtain ⟨rule, -, st, hf, hiff⟩ := h twoEmpty (List.map (fun b : U8 => UInt8.ofBitVec b.bv) twoEmpty)
      0 [] (by simp) 0#u16 0#usize 0#usize zeros rows false [] (by simp [twoEmpty]; scalar_tac)
      (by simp [twoEmpty]; scalar_tac)
    obtain ⟨o1, ho1, hv1⟩ := DnsName.usize_succ 0#usize (by scalar_tac)
    obtain ⟨o2, ho2, -⟩ := DnsName.usize_succ o1 (by simp at hv1; scalar_tac)
    simp [twoEmpty, List.foldlM, ho1, ho2] at hf
    subst hf
    have := hiff.mpr hinfo_two
    simp [DnsChars.dataRule_finish_eq] at this)
  (pin := 16059222662747350739)

/-! ## Character-strings through the reader's loop, `ReadMessage::run` -/

/-- Section counts: one answer. -/
def oneAnswer : Std.Array U16 4#usize :=
  Std.Array.make 4#usize [0#u16, 1#u16, 0#u16, 0#u16] (by simp)

/-- The reader in its data stage at offset 0, in the answer section, with
the character-string rule `pair` and RDATA ending at `e`. -/
def atData (pair : Bool) (e : Usize) : dns_message.ReadMessage :=
  ⟨zeros, 0#usize, .Data, oneAnswer, 1#usize, ⟨⟨0#usize, 0#usize⟩⟩,
    ⟨.Ok false, 0#usize, 0#u8, 0#u8, none, 0#usize, .Allowed⟩, rows,
    Std.Array.make 12#usize (List.replicate 12 0#u8) (by simp), 0#usize,
    ⟨⟨⟨0#usize, 0#usize⟩⟩, 16#u16, 1#u16, 0#u32, ⟨0#usize, e⟩⟩, .Characters 0#u8 0#usize pair,
    false, none⟩

theorem atData_count (pair : Bool) (e : Usize) :
    (atData pair e).counts.val[(atData pair e).section.val]! ≠ 0#u16 := by
  simp only [atData, oneAnswer]
  rw [Array.make_val]
  decide

theorem atData_txt (e : Usize) :
    dns_message.DataRule.new 16#u16 0#u16 0#usize (atData false e).offset =
      ok (.Ok (atData false e).data) := by
  rw [DnsChars.new_chars _ _ _ _ (Or.inl rfl)]
  rfl

theorem atData_hinfo (e : Usize) :
    dns_message.DataRule.new 13#u16 0#u16 0#usize (atData true e).offset =
      ok (.Ok (atData true e).data) := by
  rw [DnsChars.new_chars _ _ _ _ (Or.inr rfl)]
  rfl

def oneEmptyS : Slice U8 := sl oneEmpty (by simp [oneEmpty]; scalar_tac)
def twoEmptyS : Slice U8 := sl twoEmpty (by simp [twoEmpty]; scalar_tac)

#rfc_acceptance DnsData.txt_read
  (witness := ⟨oneEmpty, List.map (fun b : U8 => UInt8.ofBitVec b.bv) oneEmpty, 0, [], by simp,
    0#u16, 0#usize, false, [], atData false 1#usize, [], oneEmptyS, rfl, rfl, atData_txt _,
    by simp [atData, oneEmpty], by simp [oneEmpty], by simp [atData, oneEmpty]; scalar_tac,
    by simp [atData], by simp [atData], atData_count _ _, by simp [oneEmptyS, oneEmpty], trivial⟩)
  (mutant dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run :=
    fun m _ => ok (0#usize, { m with out := some (.Err .Rdata) }))
  (refutes := by
    intro h
    obtain ⟨t, m', hrun, -, hiff, -⟩ := h oneEmpty
      (List.map (fun b : U8 => UInt8.ofBitVec b.bv) oneEmpty) 0 [] (by simp) 0#u16 0#usize false []
      (atData false 1#usize) [] oneEmptyS rfl rfl (atData_txt _) (by simp [atData, oneEmpty])
      (by simp [oneEmpty]) (by simp [atData, oneEmpty]; scalar_tac) (by simp [atData])
      (by simp [atData]) (atData_count _ _) (by simp [oneEmptyS, oneEmpty])
    simp only [ok.injEq, Prod.mk.injEq] at hrun
    obtain ⟨-, rfl⟩ := hrun
    obtain ⟨f, hf⟩ := hiff.mp txt_one
    simp at hf)
  (pin := 15408551528215947441)

#rfc_acceptance DnsData.hinfo_read
  (witness := ⟨twoEmpty, List.map (fun b : U8 => UInt8.ofBitVec b.bv) twoEmpty, 0, [], by simp,
    0#u16, 0#usize, false, [], atData true 2#usize, [], twoEmptyS, rfl, rfl, atData_hinfo _,
    by simp [atData, twoEmpty], by simp [twoEmpty], by simp [atData, twoEmpty]; scalar_tac,
    by simp [atData], by simp [atData], atData_count _ _, by simp [twoEmptyS, twoEmpty], trivial⟩)
  (mutant dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run :=
    fun m _ => ok (0#usize, { m with out := some (.Err .Rdata) }))
  (refutes := by
    intro h
    obtain ⟨t, m', hrun, -, hiff, -⟩ := h twoEmpty
      (List.map (fun b : U8 => UInt8.ofBitVec b.bv) twoEmpty) 0 [] (by simp) 0#u16 0#usize false []
      (atData true 2#usize) [] twoEmptyS rfl rfl (atData_hinfo _) (by simp [atData, twoEmpty])
      (by simp [twoEmpty]) (by simp [atData, twoEmpty]; scalar_tac) (by simp [atData])
      (by simp [atData]) (atData_count _ _) (by simp [twoEmptyS, twoEmpty])
    simp only [ok.injEq, Prod.mk.injEq] at hrun
    obtain ⟨-, rfl⟩ := hrun
    obtain ⟨f, hf⟩ := hiff.mp hinfo_two
    simp at hf)
  (pin := 18177038671095117780)


end DnsAcceptance
