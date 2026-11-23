import RfcAcceptance
import DnsFraming
import DnsName
import DnsTail
import DnsChars
import DnsNameRun
import DnsData
import DnsMessage
import DnsRows
import DnsSatisfiable

/-! # DNS: the RFC acceptance test

The top theorems of `protocols/dns/verification`, each checked by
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
  (pin := 9127743453778573011)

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
  (pin := 12313039440236095327)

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
  (pin := 11706994678824498236)

#rfc_acceptance DnsFraming.write_parse
  (witness := ⟨empty, zero2, by simp [empty, none0, Slice.length],
    by simp [empty, none0, zero2, Slice.length], trivial⟩)
  (mutant dns_framing.StreamMessage.write_to_prefix := fun _ out => ok (.Err .Cut, out))
  (refutes := by
    intro h
    obtain ⟨n, out', hw, -⟩ := h empty zero2 (by simp [empty, none0, Slice.length])
      (by simp [empty, none0, zero2, Slice.length])
    simp at hw)
  (pin := 7513126750310248204)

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
  (pin := 17828584134023313718)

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
  (pin := 2597553280331126482)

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
  (pin := 8092755954482415747)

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
  (pin := 13695954383534917980)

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
  (pin := 5310321436927404437)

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
    simp only [dns_message.NameScan.new, ok.injEq] at hs0
    subst hs0
    obtain ⟨err, herr⟩ := extLabel_refused []
    simp only [show (12#usize).val = 12 from rfl] at hd
    rw [herr] at hd
    obtain ⟨o', ho', -⟩ := DnsName.usize_succ 12#usize (by scalar_tac)
    simp [extLabel, List.foldlM, ho'] at hf
    subst hf
    exact hd rfl)
  (pin := 13563638875210143672)

#rfc_acceptance DnsName.name_field_literal
  (witness := ⟨[], 0#usize, 0, [], zeros, rows, zeros_rep, by simp, le_refl _, by simp, trivial⟩)
  (mutant dns_message.NameScan.byte := fun s _ _ L B => ok ({ s with result := .Ok true }, L, B))
  (refutes := by
    intro h
    obtain ⟨s0, hs0, st, hf, hd⟩ := h extLabel 12#usize 13 [] zeros rows zeros_rep (by simp)
      (by simp [extLabel]) (by scalar_tac)
    simp only [dns_message.NameScan.new, ok.injEq] at hs0
    subst hs0
    obtain ⟨err, herr⟩ := extLabel_refused []
    simp only [show (12#usize).val = 12 from rfl] at hd
    rw [herr] at hd
    obtain ⟨o', ho', -⟩ := DnsName.usize_succ 12#usize (by scalar_tac)
    simp [extLabel, List.foldlM, ho'] at hf
    subst hf
    exact hd rfl)
  (pin := 3582942939976579243)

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
  (pin := 3432484404474571101)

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
  (pin := 14148096579864337549)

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
  (pin := 10644353759814951958)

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
    simp only [dns_message.TailRule.new, ok.injEq] at ht0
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
    simp [dns_message.TailRule.finish, dns_message.Bitmaps.whole, dns_message.whole] at hfin)
  (pin := 2033270348176844263)

/-- One parameter: key 1, length 0, no value. -/
def oneParam : List U8 := [0#u8, 1#u8, 0#u8, 0#u8]

#rfc_acceptance DnsTail.svc_params_rfc
  (witness := ⟨[], [], 0, [], rfl, trivial⟩)
  (mutant dns_message.TailRule.byte := fun _ _ => ok (.Err .Rdata, .Rest))
  (refutes := by
    intro h
    obtain ⟨t0, ht0, fin, hf, hiff⟩ :=
      h oneParam (List.map (fun b : U8 => UInt8.ofBitVec b.bv) oneParam) 0 [] (by simp)
    simp only [dns_message.TailRule.new, ok.injEq] at ht0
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
  (pin := 3336067261010301571)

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
    simp [dns_message.DataRule.finish] at this)
  (pin := 5840756370392559882)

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
    simp [dns_message.DataRule.finish] at this)
  (pin := 5223142528754833216)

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
  (pin := 5382836717063799239)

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
  (pin := 15791853428496678382)

/-! ## Whole-message decoder (RFC 1035 4.1, RFC 3597, RFC 4034, RFC 6891, RFC 9460) -/

#rfc_acceptance DnsMessage.read_message_rfc
  (witness := ⟨zero12, by simp [zero12]; scalar_tac, trivial⟩)
  (mutant dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run :=
    fun m _ => ok (0#usize, { m with out := some (.Err (.Shape .Cut)) }))
  (refutes := by
    intro h
    obtain ⟨p0, posF, pF, evs, errOpt, -, hfold, -, -, ⟨res, -, hres, hdec⟩, -⟩ :=
      h zero12 (by simp [zero12]; scalar_tac)
    have hfold_step : ∀ (f : (Usize × dns_message.ReadMessage × List dns_message.Event ×
          Option dns_message.Error × Bool) → Nat → Result _)
        (st st' : _) (a : Nat) (tl : List Nat),
        f st a = ok st' →
        (∀ s x, s.2.2.2.2 = true → f s x = ok s) →
        st'.2.2.2.2 = true →
        List.foldlM f st (a :: tl) = ok st' := by
      intro f st st' a tl hfa hf hdone
      rw [List.foldlM_cons, hfa, bind_tc_ok]
      induction tl with
      | nil => rfl
      | cons hd rest ih =>
        rw [List.foldlM_cons, hf st' hd hdone, bind_tc_ok]
        exact ih
    have hlen12 : zero12.val.length + 2 = 14 := by simp [zero12]
    rw [hlen12, show List.range 14 = 0 :: List.range' 1 13 by decide] at hfold
    rw [hfold_step _ _ (core.num.Usize.saturating_add 0#usize 0#usize,
        { p0 with out := none }, [], some (.Shape .Cut), true) 0 (List.range' 1 13)
      (by simp [dns_message.ReadMessage.Insts.Fictionet_codecMachineSourceResultFedEventError.next,
            core.option.Option.take])
      (fun s _ hs => by simp [hs]) rfl] at hfold
    simp only [ok.injEq, Prod.mk.injEq] at hfold
    obtain ⟨-, -, -, rfl, -⟩ := hfold
    have hzero : match Dns.decodeLenient (List.map (fun b : U8 => UInt8.ofBitVec b.bv) zero12.val) with
        | .ok _ => True | .error _ => False := by
      simp [zero12, Dns.decodeLenient, Dns.decodeWith, Dns.be16, Dns.slice, Dns.beNat,
        Dns.decodeQuestions, Dns.decodeRecords, Dns.plainRRs, Dns.optCount,
        Bind.bind, Except.bind, pure, Except.pure]
    rw [← hres] at hzero
    cases res with
    | error _ => exact hzero
    | ok m => cases hdec.1)
  (pin := 9421637701639730858)

/-! ## Per-rule rows: what the reader accepts (RFC 6891 5, 6.1.1, 6.2.6, 7) -/

/-- Two zero octets: one field of the header. -/
def zeroU16 : fictionet_pz.byteorder.U16 := Std.Array.make 2#usize [0#u8, 0#u8] (by simp)

/-- The header the mutants give the reader: every field zero. -/
def h0 : dns_message.Header :=
  ⟨zeroU16, zeroU16, zeroU16, zeroU16, zeroU16, zeroU16⟩

/-- A loop step that sets the done flag stops the fold: the step gives `st'`,
and every later step on a state whose flag is set gives that state back. -/
theorem hfold_step (f : (Usize × dns_message.ReadMessage × List dns_message.Event ×
      Option dns_message.Error × Bool) → Nat → Result (Usize × dns_message.ReadMessage ×
      List dns_message.Event × Option dns_message.Error × Bool))
    (st st' : Usize × dns_message.ReadMessage × List dns_message.Event ×
      Option dns_message.Error × Bool)
    (a : Nat) (tl : List Nat) (hfa : f st a = ok st')
    (hf : ∀ s x, s.2.2.2.2 = true → f s x = ok s) (hdone : st'.2.2.2.2 = true) :
    List.foldlM f st (a :: tl) = ok st' := by
  rw [List.foldlM_cons, hfa, bind_tc_ok]
  induction tl with
  | nil => rfl
  | cons hd rest ih =>
    rw [List.foldlM_cons, hf st' hd hdone, bind_tc_ok]
    exact ih

/-- The reader's loop runs over `List.range (n + 2)`: its first index, then `n + 1` more. -/
theorem range_two_add (n : Nat) : List.range (n + 2) = 0 :: List.range' 1 (n + 1) := by
  rw [List.range_eq_range']; rfl

/-- The first step of the mutants, `Slice::len` of the whole slice, puts the
position at the end of the slice. -/
theorem sat_len (msg : Slice U8) (h : msg.val.length + 65600 ≤ Usize.max) :
    (core.num.Usize.saturating_add 0#usize (Slice.len (Slice.drop msg 0#usize))).val =
      msg.val.length := by
  have h1 : (Slice.len (Slice.drop msg 0#usize)).val = msg.val.length := by simp
  have h0' : (0#usize).val = 0 := by simp
  rw [core.num.Usize.saturating_add_val_eq, UScalar.max_USize_eq, h1, h0', Nat.zero_add]
  exact Nat.min_eq_right (by omega)

/-- Octets that place a binary label: a header with one question, whose name
field starts with the label octet 0x41 (RFC 6891 5, RFC 1035 4.1.4). -/
def binLabelOctets : List U8 :=
  [0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 65#u8]

/-- The octets above as a slice. -/
def binLabel : Slice U8 := sl binLabelOctets (by simp [binLabelOctets]; scalar_tac)

theorem binLabel_max : binLabel.val.length + 65600 ≤ Usize.max := by
  simp [binLabel, binLabelOctets]; scalar_tac

theorem binLabel_places :
    Dns.placesBinaryLabel (List.map (fun b : U8 => UInt8.ofBitVec b.bv) binLabelOctets) = true := by
  decide +kernel

/-- Twelve zero octets are a valid message (RFC 1035 4.1.1). -/
theorem zero12_valid : Dns.Valid (List.map (fun b : U8 => UInt8.ofBitVec b.bv) zero12.val) := by
  have hzero : match Dns.decode (List.map (fun b : U8 => UInt8.ofBitVec b.bv) zero12.val) with
      | .ok _ => True | .error _ => False := by
    simp [zero12, Dns.decode, Dns.decodeWith, Dns.be16, Dns.slice, Dns.beNat,
      Dns.decodeQuestions, Dns.decodeRecords, Dns.plainRRs, Dns.optCount,
      Bind.bind, Except.bind, pure, Except.pure]
  unfold Dns.Valid
  revert hzero
  cases Dns.decode (List.map (fun b : U8 => UInt8.ofBitVec b.bv) zero12.val) with
  | ok m => intro _; exact ⟨m, rfl⟩
  | error _ => intro h; exact False.elim h

theorem q3_len : (Dns.Satisfiable.b Dns.Satisfiable.q3).length ≤ 65536 := by
  decide +kernel

/-- The octets of `Dns.Satisfiable.q3`: a query with two OPT records, which
obliges a FORMERR (RFC 6891 6.1.1). -/
def q3s : Slice U8 :=
  sl ((Dns.Satisfiable.b Dns.Satisfiable.q3).map (fun x : UInt8 => (⟨x.toBitVec⟩ : U8)))
    (by have := q3_len; simp only [List.length_map]; scalar_tac)

theorem q3s_max : q3s.val.length + 65600 ≤ Usize.max := by
  have := q3_len
  simp only [q3s, sl_val, List.length_map]
  scalar_tac

theorem q3s_wire :
    List.map (fun b : U8 => UInt8.ofBitVec b.bv) q3s.val = Dns.Satisfiable.b Dns.Satisfiable.q3 := by
  simp [q3s, List.map_map, Function.comp_def]

theorem q3s_rule :
    Dns.MustReplyFormErr true (List.map (fun b : U8 => UInt8.ofBitVec b.bv) q3s.val) := by
  rw [q3s_wire]
  exact Dns.Satisfiable.mustReply_q3

/- RFC 6891 5: "implementations MUST NOT generate or pass Binary Labels in
their communications". The reader's mutant reads the whole slice and gives a
header, so every message passes; the octets above pass with it and place a
binary label. -/
#rfc_acceptance DnsRows.reader_no_binary_labels
  (witness := trivial)
  (mutant dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run :=
    fun m s => ok (Slice.len s, { m with out := some (.Ok (.Last (.Header h0))) }))
  (refutes := by
    intro h
    obtain ⟨p0, -, -, -, -, hp0, -⟩ := DnsMessage.parse_message_full binLabel binLabel_max
    refine absurd (h (List.map (fun b : U8 => UInt8.ofBitVec b.bv) binLabelOctets)
      ⟨binLabel, p0, core.num.Usize.saturating_add 0#usize (Slice.len (Slice.drop binLabel 0#usize)),
        { p0 with out := none }, [.Header h0], ?_, binLabel_max, hp0, ?_,
        sat_len binLabel binLabel_max, List.cons_ne_nil _ _⟩) ?_
    · simp [binLabel]
    · rw [range_two_add]
      apply hfold_step
      · simp [dns_message.ReadMessage.Insts.Fictionet_codecMachineSourceResultFedEventError.next,
          core.option.Option.take]
      · intro s _ hs
        simp [hs]
      · rfl
    · rw [binLabel_places]
      decide)
  (pin := 16742700392351877971)

/- RFC 6891 6.2.6: "Conformant middleboxes MUST NOT limit DNS messages over
UDP to 512 bytes". The mutant's reader refuses every message with a shape
error, so it refuses the twelve zero octets, which are valid and within 513
octets, and the rule forbids that. -/
#rfc_acceptance DnsRows.reader_middlebox_limit
  (witness := ⟨513, by norm_num, by scalar_tac, trivial⟩)
  (mutant dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run :=
    fun m _ => ok (0#usize, { m with out := some (.Err (.Shape .Cut)) }))
  (refutes := by
    intro h
    obtain ⟨-, hall⟩ := h 513 (by norm_num) (by scalar_tac)
    obtain ⟨msg, p0, posF, pF, evs, -, -, -, hfold, -, -⟩ :=
      hall (List.map (fun b : U8 => UInt8.ofBitVec b.bv) zero12.val) zero12_valid
        (by simp [zero12])
    rw [range_two_add] at hfold
    rw [hfold_step _ _ (core.num.Usize.saturating_add 0#usize 0#usize,
        { p0 with out := none }, [], some (.Shape .Cut), true) 0
      (List.range' 1 (msg.val.length + 1))
      (by simp [dns_message.ReadMessage.Insts.Fictionet_codecMachineSourceResultFedEventError.next,
            core.option.Option.take])
      (fun _ _ hs => by simp [hs]) rfl] at hfold
    simp at hfold)
  (pin := 5817489542501478015)

/- RFC 6891 6.1.1 and 7: "a FORMERR (RFC=1) MUST be returned". The mutant's
reader accepts every message whole, so `Dns.Satisfiable.q3`, which obliges a
FORMERR, is accepted with no error, which the rule forbids. -/
#rfc_acceptance DnsRows.reader_mustReply
  (witness := ⟨q3s, q3s_max, q3s_rule, trivial⟩)
  (mutant dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run :=
    fun m s => ok (Slice.len s, { m with out := some (.Ok (.Last (.Header h0))) }))
  (refutes := by
    intro h
    obtain ⟨p0, posF, pF, evs, errOpt, -, hfold, hdis⟩ := h q3s q3s_max q3s_rule
    rw [range_two_add] at hfold
    rw [hfold_step _ _ (core.num.Usize.saturating_add 0#usize (Slice.len (Slice.drop q3s 0#usize)),
        { p0 with out := none }, [.Header h0], none, true) 0
      (List.range' 1 (q3s.val.length + 1))
      (by simp [dns_message.ReadMessage.Insts.Fictionet_codecMachineSourceResultFedEventError.next,
            core.option.Option.take])
      (fun _ _ hs => by simp [hs]) rfl] at hfold
    simp only [ok.injEq, Prod.mk.injEq] at hfold
    obtain ⟨rfl, -, rfl, rfl, -⟩ := hfold
    rw [sat_len q3s q3s_max] at hdis
    simp at hdis)
  (pin := 9086547469548222437)

/-! ## Coverage -/

#rfc_coverage (spec := DnsProtoSpec)
  -- The codec: framing, the header, EDNS options.
  Dns.deframe => DnsFraming.parse_deframe
  Dns.readFrame => DnsFraming.parse_deframe
  Dns.tcpFrame => DnsFraming.write_tcpFrame
  Dns.frameOf => DnsFraming.write_frameOf
  Dns.decodeOptions => DnsFraming.options_step
  -- The Rust header keeps ID and the flag octets as read and has no flag
  -- accessors: `header_read` shows that decodeHeader of what it keeps is
  -- decodeHeader of the message.
  Dns.decodeHeader => DnsFraming.header_read
  -- The codec: names. `NameScan::run`, the loop the reader takes a name
  -- field with, against decodeName (`DnsNameRun`).
  Dns.decodeName => DnsNameRun.name_run
  Dns.readLabels => DnsNameRun.name_run
  Dns.suffixEntries => DnsNameRun.name_run
  Dns.Name.wireLength => DnsNameRun.name_run
  -- The codec: character-strings. `ReadMessage::run` over TXT and HINFO
  -- RDATA from the data stage, against decodeRData (`DnsData`).
  Dns.decodeCharStrings => DnsData.txt_read
  Dns.decodeCharString => DnsData.hinfo_read
  Dns.expectEnd => DnsData.hinfo_read
  -- The codec: the whole-message decoder (`Message::parser` and `ReadMessage`
  -- through header, questions, records, all RDATA layouts, and EDNS OPT),
  -- against `Dns.decodeLenient`, `Dns.decode`, `Dns.optScan`, `Dns.receivedQuestions`,
  -- and `Dns.recoveredOpt` (`DnsMessage`). The encoder is not yet covered.
  Dns.decodeWith => DnsMessage.read_message_rfc
  Dns.decode => DnsMessage.read_message_rfc
  Dns.decodeLenient => DnsMessage.read_message_rfc
  Dns.decodeQuestion => DnsMessage.read_message_rfc
  Dns.decodeQuestions => DnsMessage.read_message_rfc
  Dns.rdataFormat => DnsMessage.read_message_rfc
  Dns.RDataFormat.legacy => DnsMessage.read_message_rfc
  Dns.extensionLayout => DnsMessage.read_message_rfc
  Dns.decodeRDataNames => DnsMessage.read_message_rfc
  Dns.typeBitmaps => DnsMessage.read_message_rfc
  Dns.svcParams => DnsTail.svc_params_rfc
  Dns.decodeExtension => DnsMessage.read_message_rfc
  Dns.decodeRData => DnsMessage.read_message_rfc
  Dns.decodeRecord => DnsMessage.read_message_rfc
  Dns.decodeRecords => DnsMessage.read_message_rfc
  Dns.plainRRs => DnsMessage.read_message_rfc
  Dns.optCount => DnsMessage.read_message_rfc
  Dns.optScan => DnsMessage.read_message_rfc
  Dns.scanSection => DnsMessage.read_message_rfc
  Dns.receivedQuestions => DnsMessage.read_message_rfc
  Dns.recoveredOpt => DnsMessage.read_message_rfc
  Dns.recoverAdditionalOpt => DnsMessage.read_message_rfc
  Dns.Message.literalSpelling => not covered
  Dns.Name.literalSpelling => not covered
  Dns.RData.literalSpelling => not covered
  Dns.Valid => DnsMessage.read_message_rfc
  Dns.ReceiverDecodes => DnsMessage.read_message_rfc
  Dns.Encodes => not covered
  Dns.TcpEncodes => not covered
  Dns.FullEncoding => not covered
  Dns.CountsFit => not covered
  -- What the reader accepts as a name field is a valid name (RFC 1035 2.3.4).
  Dns.Label.Valid => DnsNameRun.name_run_valid
  Dns.Name.Valid => DnsNameRun.name_run_valid
  Dns.RR.WireValid => not covered
  Dns.RR.RDataValid => DnsMessage.read_message_rfc
  -- Rules of the engines, resolvers, caches, zones and transports that use the codec.
  Dns.A6PadsOnLoad => not covered
  Dns.AaCovers => not covered
  Dns.AaOnlyForServedZones => not covered
  Dns.AdCdDisregarded => not covered
  Dns.AdResponseRule => not covered
  Dns.AdditionalAddresses => not covered
  Dns.AnswerRRSetsComplete => not covered
  Dns.AuthenticByPolicy => not covered
  Dns.AuthoritativeSource => not covered
  Dns.AuthorityRequired => not covered
  Dns.AxfrQueryTransportOk => not covered
  Dns.AxfrTransportOk => not covered
  Dns.BinaryLabelLoadPolicy => not covered
  Dns.CacheAnswerComplete => not covered
  Dns.CacheBelowAuthorityRecommended => not covered
  Dns.CacheCurrent => not covered
  Dns.CacheServes => not covered
  Dns.CacheSkipRecommended => not covered
  Dns.CacheUpdate => not covered
  Dns.CdCopied => not covered
  Dns.ClientIdleCloseRecommended => not covered
  Dns.ClientSessionIdle => not covered
  Dns.CnameChainFrom => not covered
  Dns.CnameExclusive => not covered
  Dns.CnameLoopIn => not covered
  Dns.CnameLoopSignalledRecommended => not covered
  Dns.CnameSynthesizable => not covered
  Dns.ConcurrentConnectionsRecommended => not covered
  Dns.ConflictingZoneLoad => not covered
  Dns.ConnectionReuseRecommended => not covered
  Dns.CutDataUsable => not covered
  Dns.DeadServerCache => not covered
  Dns.DeadServerCacheUpdate => not covered
  Dns.DeadServerIndication => not covered
  Dns.DeniedName => not covered
  Dns.Denies => not covered
  Dns.EdnsFallbackRecommended => not covered
  Dns.Exceeds => not covered
  Dns.ExternalTargetsValid => not covered
  Dns.FailureCacheAdmit => not covered
  Dns.FormErrReply => not covered
  Dns.ForwarderNoBinaryLabels => not covered
  Dns.ForwarderTransactions => not covered
  Dns.IdleTimerResetRecommended => not covered
  Dns.InDomainGlue => not covered
  Dns.LowestTtlFrom => not covered
  Dns.MatchOnConnection => not covered
  Dns.MayIssueOnConnection => not covered
  Dns.MiddleboxUdpLimit => not covered
  Dns.MustReplyFormErr => not covered
  Dns.NeededInResponse => not covered
  Dns.NegativeCacheAdmit => not covered
  Dns.NegativeCacheServes => not covered
  Dns.NegativeCacheServesRecommended => not covered
  Dns.NegativeCacheUpdate => not covered
  Dns.NegativeSoaTtl => not covered
  Dns.NegativeTruncation => not covered
  Dns.NonEdnsResponse => not covered
  Dns.NotImpResponse => not covered
  Dns.NsMxTargetsHaveAddresses => not covered
  Dns.NxDomainCutRecommended => not covered
  Dns.OptNotForwarded => not covered
  Dns.OptProcessing => not covered
  Dns.OutstandingPortsDiffer => not covered
  Dns.Pairwise₂ => not covered
  Dns.PayloadAdvertisementRecommended => not covered
  Dns.PipelinedQueriesAnsweredRecommended => not covered
  Dns.PipelinedQueriesHandled => not covered
  Dns.PipeliningRecommended => not covered
  Dns.PortExclusionsUnavailable => not covered
  Dns.PureForwarder => not covered
  Dns.QueryAddressing => not covered
  Dns.QueryPortRange => not covered
  Dns.QuerySenderRules => not covered
  Dns.QuestionMatches => not covered
  Dns.QuestionSelectsType => not covered
  Dns.RDataOnLoad => not covered
  Dns.RDataTransparent => not covered
  Dns.RRSetTtl => not covered
  Dns.ReacquireRejectedRRSet => not covered
  Dns.ReceiverDecompressionRecommended => DnsMessage.read_message_rfc
  Dns.RecursionResponseRules => not covered
  Dns.ReferralTruncation => not covered
  Dns.RequestorPayloadState => not covered
  Dns.ResolverResponseMatches => not covered
  Dns.ResolverResponseValid => not covered
  Dns.ResponseMatches => not covered
  Dns.ResponseQuestions => not covered
  Dns.ResponseRRSetRules => not covered
  Dns.ResponseTo => not covered
  Dns.ResponseTransportOk => not covered
  Dns.RetryAfterCloseRecommended => not covered
  Dns.SameData => not covered
  Dns.SameOwnerType => not covered
  Dns.SameRR => not covered
  Dns.SameRRSet => not covered
  Dns.SelectGlue => not covered
  Dns.SenderRules => not covered
  Dns.ServerFailureCache => not covered
  Dns.ServerFailureCacheUpdate => not covered
  Dns.ServerResponseRules => not covered
  Dns.SoaMnameRule => not covered
  Dns.SourceAddressUnpredictableRecommended => not covered
  Dns.SrvTargetsValid => not covered
  Dns.StandardQuestionError => not covered
  Dns.StandardQuestionOverflow => not covered
  Dns.SupportsBothTransports => not covered
  Dns.TargetRules => not covered
  Dns.TargetsNotAliases => not covered
  Dns.TcReplyHandling => not covered
  Dns.TcpCloseAllowed => not covered
  Dns.TcpCloseRecommended => not covered
  Dns.TcpResponseStep => not covered
  Dns.TcpServerSchedulingRecommended => not covered
  Dns.TcpTruncation => not covered
  Dns.TcpWritesRecommended => not covered
  Dns.TerminalAnswer => not covered
  Dns.Truncates => not covered
  Dns.Truncation => not covered
  Dns.UdpReplyAddressing => not covered
  Dns.UdpRequestFits => not covered
  Dns.UdpResponseFits => not covered
  Dns.UdpTruncation => not covered
  Dns.UnpredictableQueryIdentity => not covered
  Dns.UnsupportedQuestionError => not covered
  Dns.WildcardSource => not covered
  Dns.ZoneAnswerComplete => not covered
  Dns.ZoneAvailableOnTwoServers => not covered
  Dns.ZoneCutDataIgnored => not covered
  Dns.ZoneNxtUnique => not covered
  Dns.ZoneResponseTtl => not covered
  Dns.ZoneStructure => not covered
  Dns.ZoneTtlsUniform => not covered
  Dns.ZoneWildcardRules => not covered
  Dns.hasAddress => not covered
  Dns.isAlias => not covered
  Dns.serialLt => not covered
  Dns.Endpoint.SameFamily => not covered
  Dns.Endpoint.Valid => not covered
  Dns.FailureEntry.Applies => not covered
  Dns.Name.AtOrBelow => not covered
  Dns.Name.Equiv => not covered
  Dns.NegativeEntry.Covers => not covered
  Dns.Opt.SameMeaning => not covered
  Dns.RR.Recased => not covered
  Dns.RR.TtlReadingAllowed => not covered
  Dns.Zone.Contains => not covered
  Dns.Zone.DnameMatch => not covered
  Dns.Zone.NameExists => not covered

end DnsAcceptance
