import DhcpEngine.Effect.Client.Encode.Pairs
import FictionetEngineDhcp.Groups.server_select_Draft

/-! # The octets of a client send conform

`DhcpEncode.conforms_of_encoded_areas` proves a message conforms from an
option list held as `OptionEntry` rows over a values buffer. A client send
writes its options from the configuration instead, so `entriesFrom e0 0 P` and
`valuesOf P` hold the send's (code, value) pairs `P` in that form, each row
written over a row `e0` the code made.
`conforms_of_pairs`: octets that hold the header, the instances of `P`,
'end' and pad octets are a `Conforms` encoding of `pairsMessage`, the
message of the fixed fields and the values of `P`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpRead DhcpDecode DhcpEncode DhcpWriter DhcpSpecFacts DhcpOptionKind

namespace DhcpClientEncode

/-- The value octets of the pairs `P`, one after another. -/
def valuesOf (P : List (UInt8 × Dhcp.Bytes)) : List U8 := P.flatMap (fun p => p.2.map toW)

/-- The rows of the pairs `P`, their values from offset `st` on, each written
over the row `e0`. -/
def entriesFrom (e0 : dhcp.OptionEntry) : Nat → List (UInt8 × Dhcp.Bytes) → List dhcp.OptionEntry
  | _, [] => []
  | st, p :: r =>
    { e0 with code := toW p.1, start := DhcpArea.Usn st, len := DhcpArea.Usn p.2.length } ::
      entriesFrom e0 (st + p.2.length) r

theorem valuesOf_length (P : List (UInt8 × Dhcp.Bytes)) :
    (valuesOf P).length = (P.map (fun p => p.2.length)).sum := by
  induction P with
  | nil => rfl
  | cons p r ih =>
    simp only [valuesOf, List.flatMap_cons, List.length_append, List.length_map, List.map_cons,
      List.sum_cons] at ih ⊢
    omega

/-- Properties of the option rows `entriesFrom e0 st P` over buffer `V`. -/
structure EntriesFromFacts (e0 : dhcp.OptionEntry) (V : Slice U8) (P : List (UInt8 × Dhcp.Bytes))
    (st : Nat) : Prop where
  entry_mem : ∀ e ∈ entriesFrom e0 st P, e.start.val + e.len.val ≤ V.val.length ∧
    ∃ p ∈ P, e.code = toW p.1 ∧ entryBytes e V = p.2
  pair_mem : ∀ p ∈ P, ∃ e ∈ entriesFrom e0 st P, e.code = toW p.1 ∧ entryBytes e V = p.2
  codes : (entriesFrom e0 st P).map (·.code) = P.map (fun p => toW p.1)
  direct_insts : directInsts (entriesFrom e0 st P) V = P.flatMap (fun p => chunksInsts p.1 p.2)
  cost_sum : ((entriesFrom e0 st P).map (fun e => minTlvCost e.len.val)).sum =
    (P.map (fun p => minTlvCost p.2.length)).sum
  find_bytes : ∀ c, ((entriesFrom e0 st P).find? (fun e => ofW e.code == c)).map
    (fun e => entryBytes e V) = (P.find? (fun p => p.1 == c)).map (·.2)

/-- What the rows from `st` on say, when the buffer `V` holds their values
there. -/
theorem entriesFrom_facts (e0 : dhcp.OptionEntry) (V : Slice U8) :
    ∀ (P : List (UInt8 × Dhcp.Bytes)) (st : Nat),
      V.val.drop st = valuesOf P → st ≤ V.val.length → st + (valuesOf P).length < 2 ^ 16 →
      EntriesFromFacts e0 V P st := by
  intro P
  induction P with
  | nil =>
    intro st _ _ _
    exact {
      entry_mem := by simp [entriesFrom]
      pair_mem := by simp
      codes := rfl
      direct_insts := rfl
      cost_sum := rfl
      find_bytes := fun _ => rfl
    }
  | cons p r ih =>
    intro st hd hst hb
    have hvl : (valuesOf (p :: r)).length = p.2.length + (valuesOf r).length := by
      simp [valuesOf]
    have hd' : V.val.drop (st + p.2.length) = valuesOf r := by
      rw [← List.drop_drop, hd]
      simp [valuesOf]
    have hlen : st + (valuesOf (p :: r)).length ≤ V.val.length := by
      have := congrArg List.length hd
      simp only [List.length_drop] at this
      omega
    have hih := ih (st + p.2.length) hd' (by omega) (by omega)
    have hs : (DhcpArea.Usn st).val = st := DhcpArea.Usn_val_lt st (by omega)
    have hl : (DhcpArea.Usn p.2.length).val = p.2.length := DhcpArea.Usn_val_lt _ (by omega)
    set e1 : dhcp.OptionEntry :=
      { e0 with code := toW p.1, start := DhcpArea.Usn st, len := DhcpArea.Usn p.2.length } with he1
    have hbytes : entryBytes e1 V = p.2 := by
      simp only [entryBytes, he1, hs, hl, List.slice]
      rw [hd, Nat.add_sub_cancel_left]
      simp [valuesOf, List.take_left', Function.comp_def]
    have hbound : e1.start.val + e1.len.val ≤ V.val.length := by
      simp only [he1, hs, hl]; omega
    have hcons : entriesFrom e0 st (p :: r) = e1 :: entriesFrom e0 (st + p.2.length) r := rfl
    refine {
      entry_mem := by
        rw [hcons]
        intro e he
        rcases List.mem_cons.mp he with rfl | he
        · exact ⟨hbound, p, List.mem_cons_self, ⟨rfl, hbytes⟩⟩
        · obtain ⟨hb1, q, hq, ⟨hq1, hq2⟩⟩ := hih.entry_mem e he
          exact ⟨hb1, q, List.mem_cons_of_mem _ hq, ⟨hq1, hq2⟩⟩
      pair_mem := by
        rw [hcons]
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact ⟨e1, List.mem_cons_self, rfl, hbytes⟩
        · obtain ⟨e, he, h1, h2⟩ := hih.pair_mem q hq
          exact ⟨e, List.mem_cons_of_mem _ he, h1, h2⟩
      codes := by rw [hcons]; simp [hih.codes, he1]
      direct_insts := by
        rw [hcons]
        have : directInsts (e1 :: entriesFrom e0 (st + p.2.length) r) V =
            chunksInsts (ofW e1.code) (entryBytes e1 V) ++
              directInsts (entriesFrom e0 (st + p.2.length) r) V := rfl
        rw [this, hih.direct_insts, hbytes]
        simp [he1]
      cost_sum := by rw [hcons]; simp [hih.cost_sum, he1, hl]
      find_bytes := by
        rw [hcons]
        intro c
        rw [List.find?_cons, List.find?_cons]
        have hc : ofW e1.code = p.1 := by simp [he1]
        rw [hc]
        split
        · simp [hbytes]
        · exact hih.find_bytes c
    }

theorem entriesFrom_length (e0 : dhcp.OptionEntry) : ∀ (P : List (UInt8 × Dhcp.Bytes)) (st : Nat),
    (entriesFrom e0 st P).length = P.length
  | [], _ => rfl
  | _ :: r, st => by simp [entriesFrom, entriesFrom_length e0 r]

/-- The instances of the pairs, written, are the pairs' option octets. -/
theorem flatMap_chunks (P : List (UInt8 × Dhcp.Bytes)) :
    (P.flatMap (fun p => chunksInsts p.1 p.2)).flatMap (fun p => tlvBytes p.1 p.2) =
      P.flatMap (fun p => chunksBytes p.1 p.2) := by
  induction P with
  | nil => rfl
  | cons p r ih => simp only [List.flatMap_cons, List.flatMap_append, ih]; rfl

theorem flatMap_chunksBytes_length (P : List (UInt8 × Dhcp.Bytes)) :
    (P.flatMap (fun p => chunksBytes p.1 p.2)).length =
      (P.map (fun p => minTlvCost p.2.length)).sum := by
  induction P with
  | nil => rfl
  | cons p r ih => simp [List.flatMap_cons, chunksBytes_length, ih]

theorem sum_length_le_cost (P : List (UInt8 × Dhcp.Bytes)) :
    (P.map (fun p => p.2.length)).sum ≤ (P.map (fun p => minTlvCost p.2.length)).sum := by
  induction P with
  | nil => simp
  | cons p r ih =>
    simp only [List.map_cons, List.sum_cons]
    have := DhcpEncode.minTlvCost_ge p.2.length
    omega

/-- Two messages with the same fields are the same message. -/
theorem message_ext {m m' : Dhcp.Message} (h1 : m.op = m'.op) (h2 : m.htype = m'.htype)
    (h3 : m.hlen = m'.hlen) (h4 : m.hops = m'.hops) (h5 : m.xid = m'.xid)
    (h6 : m.secs = m'.secs) (h7 : m.broadcast = m'.broadcast)
    (h8 : m.reservedFlags = m'.reservedFlags) (h9 : m.ciaddr = m'.ciaddr)
    (h10 : m.yiaddr = m'.yiaddr) (h11 : m.siaddr = m'.siaddr) (h12 : m.giaddr = m'.giaddr)
    (h13 : m.chaddr = m'.chaddr) (h14 : m.sname = m'.sname) (h15 : m.file = m'.file)
    (h16 : m.opts = m'.opts) : m = m' := by
  cases m; cases m'
  simp only at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
  subst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
  rfl

/-- The message `write_fixed` and the option rows describe is the spec
message of the send. -/
theorem target_eq (s : Send) (cfg : ClientConfig) (vals : List U8) (fx : dhcp.Fixed)
    (O : Slice dhcp.OptionEntry) (V : Slice U8) (hfx : Send.fixed s cfg = ok fx)
    (hopts : ∀ c, (O.val.find? (fun e => ofW e.code == c)).map (fun e => entryBytes e V) =
      (DhcpEngineSend.sendToMessage cfg vals s).opts c) :
    targetMessage fx noSlice noSlice O V = DhcpEngineSend.sendToMessage cfg vals s := by
  obtain ⟨rfx⟩ := fixed_spec s cfg
  have hfx' := rfx.result
  rw [hfx] at hfx'
  have hEq : fx = rfx.fixed := by simpa using hfx'
  subst hEq
  have hhw := DhcpEngineSend.hwOf_length_le cfg
  apply message_ext
  · simp [targetMessage, DhcpEngineSend.sendToMessage, rfx.op]
  · simp only [targetMessage, DhcpEngineSend.sendToMessage, rfx.htype]; rfl
  · simp only [targetMessage, DhcpEngineSend.sendToMessage]
    apply UInt8.toNat_inj.mp
    rw [ofW_toNat]; simp only [UInt8.toNat_ofNat', Nat.reducePow]; rw [rfx.hlen]
    omega
  · simp only [targetMessage, DhcpEngineSend.sendToMessage, rfx.hops]; rfl
  · simp only [targetMessage, DhcpEngineSend.sendToMessage, rfx.xid]; rfl
  · simp only [targetMessage, DhcpEngineSend.sendToMessage, rfx.secs]; rfl
  · simp only [targetMessage, DhcpEngineSend.sendToMessage, rfx.flags]
    cases s.broadcast <;> decide
  · simp only [targetMessage, DhcpEngineSend.sendToMessage, rfx.flags]
    cases s.broadcast <;> decide
  · simp only [targetMessage, DhcpEngineSend.sendToMessage, rfx.ciaddr]; rfl
  · simp only [targetMessage, DhcpEngineSend.sendToMessage, rfx.yiaddr]; rfl
  · simp only [targetMessage, DhcpEngineSend.sendToMessage, rfx.siaddr]; rfl
  · simp only [targetMessage, DhcpEngineSend.sendToMessage, rfx.giaddr]; rfl
  · simp only [targetMessage, DhcpEngineSend.sendToMessage, rfx.chaddr, List.map_append,
      List.map_replicate, DhcpEngineSend.chaddrOf, DhcpEngineSend.specBytes]
    rw [List.take_of_length_le (by simp only [List.length_map]; exact hhw)]
    rfl
  · simp [targetMessage, DhcpEngineSend.sendToMessage, rfx.overload, ovOf, Dhcp.usesSname, wire,
      Std.Array.empty]
  · simp [targetMessage, DhcpEngineSend.sendToMessage, rfx.overload, ovOf, Dhcp.usesFile, wire,
      Std.Array.empty]
  · funext c
    exact hopts c

/-- `Client::encode` of a send whose options fit before the octet kept for
'end': its octets are a `Conforms` encoding of the send's spec message
(RFC 2131 section 2, RFC 2132, RFC 3396), under the checks the
builder makes. -/
theorem encoded_conforms {B M O Q V W S : Type} (inst : Memory M B O Q V W S)
    (c : Client B M O Q V W S) (s : Send) (values out : Slice U8)
    (view : inst.coreconvertAsRefSelf_ValuesSliceU8Inst.as_ref c.values = ok values)
    (hacc : Accepted c.config values.val) (hout : 300 ≤ out.val.length)
    (hroom : 241 + (encBytes s c.config values.val).length ≤ min out.val.length 65507) :
    ∃ n out', Client.encode inst c s out = ok (some n, out') ∧ n.val ≤ 65507 ∧
      Dhcp.Conforms ((out'.val.take n.val).map ofW)
        (DhcpEngineSend.sendToMessage c.config values.val s) := by
  have hfilt : s.prl = .Filtered → ∀ sp, c.config.prl = some sp →
      (DhcpEngineSend.spanOctets values.val sp).filter DhcpEngineSend.keptBeforeDiscover ≠ [] :=
    fun _ sp hsp => (hacc.prl sp hsp).2.2
  obtain ⟨re⟩ := encode_spec inst c s values out view hout hfilt hroom
  let fx := re.fixed
  let n := re.len
  let out' := re.out'
  have hfx := re.fixed_ok
  have henc := re.result
  have hn : n.val = max (241 + (encBytes s c.config values.val).length) 300 := re.len_eq
  have hnl : n.val ≤ out'.val.length := re.len_le_out
  have hn65 : n.val ≤ 65507 := re.len_le_max
  have hhdr := re.header
  have harea := re.area
  obtain ⟨rfx⟩ := fixed_spec s c.config
  have hfx' := rfx.result
  rw [hfx] at hfx'
  have hEq : fx = rfx.fixed := by simpa using hfx'
  have hov : fx.overload = .None := hEq ▸ rfx.overload
  have hop : fx.header.op = 1#u8 := hEq ▸ rfx.op
  set P := pairsOf s c.config values.val with hPdef
  have hE := encBytes_eq s c.config values.val
  have hcost : (P.map (fun p => minTlvCost p.2.length)).sum ≤ 65507 := by
    have h1 := flatMap_chunksBytes_length P
    rw [← hE] at h1
    omega
  have hvl : (valuesOf P).length ≤ 65507 := by
    rw [valuesOf_length]
    exact le_trans (sum_length_le_cost P) hcost
  obtain ⟨V, hV⟩ : ∃ V : Slice U8, V.val = valuesOf P :=
    ⟨Slice.from (valuesOf P) (by have := hvl; scalar_tac), Slice.from_val _ _⟩
  -- A row the code made (the first row of `Draft::new`), for the rows to be
  -- written over.
  obtain ⟨d, -⟩ : ∃ d, server.select.Draft.new = ok d := ⟨_, rfl⟩
  have hd0 : d.entries.val.length = 160 := d.entries.property
  let e0 := d.entries.val[0]'(by omega)
  have hOl : (entriesFrom e0 0 P).length ≤ 9 := by
    rw [entriesFrom_length]; exact pairsOf_length s c.config values.val
  obtain ⟨O, hO⟩ : ∃ O : Slice dhcp.OptionEntry, O.val = entriesFrom e0 0 P :=
    ⟨Slice.from (entriesFrom e0 0 P) (by have := hOl; scalar_tac), Slice.from_val _ _⟩
  have hef := entriesFrom_facts e0 V P 0 (by rw [List.drop_zero, hV]) (Nat.zero_le _) (by omega)
  have f1 := hef.entry_mem
  have f3 := hef.codes
  have f4 := hef.direct_insts
  have f5 := hef.cost_sum
  have f6 := hef.find_bytes
  rw [← hO] at f1 f3 f4 f5 f6
  have hnd : (O.val.map (·.code)).Nodup := by
    rw [f3]
    have hm : P.map (fun p => toW p.1) = (P.map (·.1)).map toW := by
      simp [List.map_map, Function.comp_def]
    rw [hm]
    exact List.Nodup.map (fun a b h => by simpa using congrArg ofW h)
      (pairsOf_nodup s c.config values.val)
  have hcode : ∀ i (hi : i < O.val.length), ∃ p ∈ P, O.val[i].code = toW p.1 ∧
      entryBytes O.val[i] V = p.2 := fun i hi => (f1 _ (List.getElem_mem hi)).2
  have hnot : ∀ i (hi : i < O.val.length) (n : Nat), n < 256 → UInt8.ofNat n ∉ clientCodes →
      O.val[i].code.val ≠ n := by
    intro i hi n hn hnc h
    obtain ⟨p, hp, hc, -⟩ := hcode i hi
    apply hnc
    have hpc : p.1 = UInt8.ofNat n := by
      apply code_of_toNat hn
      rw [← ofW_toW p.1, ← hc, ofW_toNat, h]
    rw [← hpc]
    exact pairsOf_code_mem hp
  have h53 : (O.val.find? (fun e => ofW e.code == 53)).map (fun e => entryBytes e V) =
      some [(DhcpEngineSend.sendTypeToMessageType s.kind).code] := by
    rw [f6, pairs_opts]
    simp [DhcpEngineSend.sendToMessage]
  obtain ⟨e53, hfe, he53⟩ := Option.map_eq_some_iff.mp h53
  have hc53 : ofW e53.code = 53 := by simpa using List.find?_some hfe
  obtain ⟨i53, hi53, hie⟩ := List.getElem_of_mem (List.mem_of_find?_eq_some hfe)
  have hval : OptionsValid fx O V := {
    codes_ne := fun i hi => ⟨fun h => hnot i hi 0 (by decide) (by decide) (by rw [h]; rfl),
      fun h => hnot i hi 255 (by decide) (by decide) (by rw [h]; rfl)⟩
    nodup := hnd
    bounds := fun i hi => (f1 _ (List.getElem_mem hi)).1
    kind_ok := by
      intro i hi k hk
      obtain ⟨p, hp, hc, hb⟩ := hcode i hi
      obtain ⟨k', hk', hd⟩ := pairs_kind_ok s c.config values.val hacc p hp
      rw [hc, ofW_toW, hk'] at hk
      obtain rfl := Option.some.inj hk
      rw [hb]
      exact hd
    has_53 := by
      refine ⟨i53, hi53, DhcpEngineSend.sendTypeToMessageType s.kind, ⟨?_, ?_, ?_⟩⟩
      · rw [hie, (ofW_eq _ _).mp hc53]; rfl
      · rw [hie, he53]
        cases s.kind <;> rfl
      · rw [hop]
        cases s.kind <;> simp [DhcpEngineSend.sendTypeToMessageType, Dhcp.MessageType.fromClient]
    ov_52 := ⟨fun _ i hi h => hnot i hi 52 (by decide) (by decide) (by rw [h]; rfl),
      fun h => absurd hov h⟩
    bcast_ok := fun i hi h => absurd (by rw [h]; rfl) (hnot i hi 28 (by decide) (by decide))
    cost_le := by rw [f5]; exact hcost }
  have hpos : 240 ≤ n.val := by omega
  have harea' : (out'.val.slice 240 n.val).map ofW =
      (P.flatMap (fun p => chunksInsts p.1 p.2)).flatMap (fun p => tlvBytes p.1 p.2) ++
        (255 :: List.replicate (n.val - 241 - (encBytes s c.config values.val).length) 0) := by
    rw [harea, flatMap_chunks, ← hE]
  have hopt_ok : ∀ p ∈ P.flatMap (fun p => chunksInsts p.1 p.2),
      p.1 ≠ 0 ∧ p.1 ≠ 255 ∧ p.2.length ≤ 255 := by
    intro p hp
    obtain ⟨q, hq, hpq⟩ := List.mem_flatMap.mp hp
    obtain ⟨h1, h2⟩ := chunksInsts_codes q.1 q.2 p hpq
    obtain ⟨a, b, -, -⟩ := clientCodes_ne (pairsOf_code_mem hq)
    exact ⟨h1 ▸ a, h1 ▸ b, h2⟩
  have hany : (P.flatMap (fun p => chunksInsts p.1 p.2)).any (fun p => p.1 == 52) = false := by
    rw [List.any_eq_false]
    intro p hp
    obtain ⟨q, hq, hpq⟩ := List.mem_flatMap.mp hp
    obtain ⟨h1, -⟩ := chunksInsts_codes q.1 q.2 p hpq
    obtain ⟨-, -, c52, -⟩ := clientCodes_ne (pairsOf_code_mem hq)
    simp [h1, c52]
  have h52 : Dhcp.collect (P.flatMap (fun p => chunksInsts p.1 p.2)) 52 =
      match ovOf fx.overload with
      | none => none
      | some .file => some [1] | some .sname => some [2] | some .both => some [3] := by
    rw [hov]
    have hs := DhcpSpecFacts.collect_isSome (P.flatMap (fun p => chunksInsts p.1 p.2)) 52
    rw [hany] at hs
    cases hc : Dhcp.collect (P.flatMap (fun p => chunksInsts p.1 p.2)) 52 with
    | none => rfl
    | some _ => simp [hc] at hs
  have hcollect : ∀ c : UInt8,
      Dhcp.collect (P.flatMap (fun p => chunksInsts p.1 p.2) ++ [] ++ []) c =
        (targetMessage fx noSlice noSlice O V).opts c := by
    intro c
    rw [List.append_nil, List.append_nil, ← f4, collect_directInsts O V hnd c]
    rfl
  have hnofile : Dhcp.usesFile (ovOf fx.overload) = false := by rw [hov]; rfl
  have hnosname : Dhcp.usesSname (ovOf fx.overload) = false := by rw [hov]; rfl
  obtain ⟨rd, hdec, hmsg, ⟨-, hdev, -, -⟩⟩ := conforms_of_encoded_areas fx noSlice noSlice O V out'
    n.val hnl hpos hn65 (fixed_inputs_ok s c.config fx out' hfx (by omega)) hhdr hval
    (P.flatMap (fun p => chunksInsts p.1 p.2)) [] [] _ harea' hopt_ok
    (fun h => absurd h (by rw [hnofile]; simp)) (fun _ => rfl)
    (fun h => absurd h (by rw [hnosname]; simp)) (fun _ => rfl) h52 hcollect
  have htarget := target_eq s c.config values.val fx O V hfx (fun c => by rw [f6, pairs_opts])
  exact ⟨n, out', henc, ⟨hn65, rd, hdec, ⟨hmsg.trans htarget, hdev⟩⟩⟩

end DhcpClientEncode
