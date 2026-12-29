import DnsEngine.Lemmas.Responder.Lookup.Built.Inv

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderLookupFrame DnsResponderFinish

namespace DnsResponderLookupBuilt
variable {M Z R B O S X : Type}

/-! ## Names in the stage and the lookup's steps -/

/-- The stage holds a valid name at `a`, of `l` octets, inside the staged
octets. -/
def NameIn (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    (rp : responder.write.Reply) (a l : Usize) : Prop :=
  ∃ m : Dns.Name, m.Valid ∧ l.val = m.flat.length ∧
    ∀ st, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st →
      Dns.Wire.At (wireOf (st.val.take rp.staged.val)) a.val m.flat

theorem at_take_mono {x : List Std.U8} {k k' p : Nat} {b : Dns.Bytes} (hk : k ≤ k')
    (h : Dns.Wire.At (wireOf (x.take k)) p b) : Dns.Wire.At (wireOf (x.take k')) p b := by
  apply at_prefix _ h
  have : x.take k = (x.take k').take k := by rw [List.take_take, Nat.min_eq_left hk]
  rw [this]; exact List.take_prefix _ _

theorem NameIn.moves {MI : responder.Memory M Z R B O S X} {s s' : responder.Server M Z R B O S X}
    {rp rp' : responder.write.Reply} {a l : Usize} (h : NameIn MI s rp a l)
    (hm : Moves MI rp.staged.val s rp s' rp') (hlaw : DnsResponderArena.MemoryLawful MI) :
    NameIn MI s' rp' a l := by
  obtain ⟨m, hv, hl, hat⟩ := h
  refine ⟨m, hv, hl, fun st' h' => ?_⟩
  obtain ⟨st, _, v⟩ := hlaw.stage s.arenas.stage
  have hst := v.as_ref
  obtain ⟨st'', h'', -, htk⟩ := hm.keeps.stage hst
  rw [h', ok.injEq] at h''; subst h''
  have h1 := hat st hst
  rw [← htk] at h1
  exact at_take_mono hm.staged h1

/-- A name in the staged octets, read as `zones_same_name_rfc` asks. -/
theorem drop_of_at {x : List Std.U8} {k a : Nat} {b : Dns.Bytes}
    (h : Dns.Wire.At (wireOf (x.take k)) a b) :
    ∃ rest, (x.drop a).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = b ++ rest := by
  obtain ⟨post, hp⟩ := h
  by_cases ha : a ≤ (x.take k).length
  · refine ⟨post ++ (wireOf (x.drop k)), ?_⟩
    have e : x = x.take k ++ x.drop k := (List.take_append_drop k x).symm
    conv_lhs => rw [e]
    rw [List.drop_append_of_le_length ha, List.map_append]
    have : (List.map (fun c : Std.U8 => UInt8.ofBitVec c.bv) ((x.take k).drop a)) = b ++ post := by
      simpa [wireOf, List.map_drop] using hp
    rw [this, List.append_assoc]; rfl
  · have h0 : (wireOf (x.take k)).drop a = [] := by
      simp only [wireOf, List.drop_eq_nil_iff, List.length_map]; omega
    rw [h0] at hp
    have hb : b = [] := (List.append_eq_nil_iff.mp hp.symm).1
    subst hb
    exact ⟨_, rfl⟩

/-- What one step of the lookup leaves: when the answer is complete, the
invariant; when it goes on to the name at `a`, the invariant with nothing
past the answer section, and the name in the stage; when it hands the name at
`a` back as missing, that name in the stage. -/
structure StepOk (MI : responder.Memory M Z R B O S X) (config : responder.Config) (held : List Dns.RR)
    (s : responder.Server M Z R B O S X) (rp : responder.write.Reply)
    (r : core.result.Result responder.resolve.Step responder.resolve.Full) : Prop where
  done : r = .Ok .Done → Inv MI config held .Extra s rp
  next : ∀ a l, r = .Ok (.Next a l) → Inv MI config held .Answer s rp ∧ NameIn MI s rp a l
  missing : ∀ a l, r = .Ok (.Missing a l) → NameIn MI s rp a l

theorem stepOk_err (MI : responder.Memory M Z R B O S X) (config : responder.Config) (held : List Dns.RR)
    (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (e : responder.resolve.Full) :
    StepOk MI config held s rp (.Err e) :=
  ⟨fun h => (by cases h), fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩

theorem stepOk_res (MI : responder.Memory M Z R B O S X) (config : responder.Config) (held : List Dns.RR)
    (s : responder.Server M Z R B O S X) (rp : responder.write.Reply)
    {r : core.result.Result Never responder.resolve.Full}
    {r1 : core.result.Result responder.resolve.Step responder.resolve.Full}
    (h : core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual _
      (core.convert.FromSame responder.resolve.Full) r = ok r1) : StepOk MI config held s rp r1 := by
  obtain ⟨e, rfl⟩ := from_residual_err h; exact stepOk_err MI config held s rp e

theorem stepOk_done (MI : responder.Memory M Z R B O S X) {config : responder.Config} {held : List Dns.RR}
    {ph : responder.resolve.Part} {s : responder.Server M Z R B O S X} {rp : responder.write.Reply}
    (h : Inv MI config held ph s rp) : StepOk MI config held s rp (.Ok .Done) :=
  ⟨fun _ => h.mono (by cases ph <;> simp [rank]), fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩

theorem Keeps.zones_len {MI : responder.Memory M Z R B O S X} {k : Nat} {s s' : responder.Server M Z R B O S X}
    (h : Keeps MI k s s') : s'.zones_len = s.zones_len := by
  obtain ⟨t, t2, rfl, -⟩ := h
  rfl

theorem stepOk_doneOr (MI : responder.Memory M Z R B O S X) {config : responder.Config} {held : List Dns.RR}
    {ph : responder.resolve.Part} {s : responder.Server M Z R B O S X} {rp : responder.write.Reply}
    {r : core.result.Result Unit responder.resolve.Full} (h : r = .Ok () → Inv MI config held ph s rp) :
    StepOk MI config held s rp (DnsEffect.Responder.Resolve.doneOr r) := by
  cases r with
  | Ok u => exact stepOk_done MI (h rfl)
  | Err e => exact stepOk_err MI config held s rp ()

/-- The walk of `add_once` adds zone row `d` to the answer unless it is
there. -/
theorem add_once_walk_inv (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : Inv MI config held .Answer s rp)
    {d : Usize} (hd : d.val < s.records_len.val) {row : responder.RecordRow} {n : Usize}
    {r : core.result.Result Unit responder.resolve.Full} {s' : responder.Server M Z R B O S X}
    {rp' : responder.write.Reply} (w : DnsEffect.Responder.Resolve.AddOnce.Walk MI s rp d row n r s' rp') :
    SameHead rp rp' ∧ (r = .Ok () → Inv MI config held .Answer s' rp') := by
  match w with
  | .present .. => exact ⟨SameHead.refl _, fun _ => hI⟩
  | .next (rest := rest) .. => exact add_once_walk_inv MI hlaw hI hd rest
  | .added (add := add) .. =>
    have _hadd := add_inv MI hlaw hI .Answer le_rfl d .Own [] hd (fun a l h => by cases h)
      (addrRow_low _ (by simp [rank])) add
    exact ⟨⟨_hadd.rcode, _hadd.aa, _hadd.blocked⟩, fun _ => (_hadd.on_ok _ rfl).1⟩
  | .full (add := add) .. =>
    have _hadd := add_inv MI hlaw hI .Answer le_rfl d .Own [] hd (fun a l h => by cases h)
      (addrRow_low _ (by simp [rank])) add
    exact ⟨⟨_hadd.rcode, _hadd.aa, _hadd.blocked⟩, fun h => by cases h⟩

/-- `add_once` adds zone row `d` to the answer unless it is there. -/
theorem add_once_inv (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : Inv MI config held .Answer s rp)
    (d : Usize) (hd : d.val < s.records_len.val) {r s' rp'}
    (h : responder.resolve.Server.add_once MI s rp d = ok (r, s', rp')) :
    SameHead rp rp' ∧ (r = .Ok () → Inv MI config held .Answer s' rp') := by
  cases (DnsEffect.Responder.Resolve.add_once_effect MI s rp d r s' rp').mp h with
  | mk read walk => exact add_once_walk_inv MI hlaw hI hd walk

/-- Zone row `i` that `node`'s walk takes is a zone row. -/
theorem node_at_lt {MI : responder.Memory M Z R B O S X} {s : responder.Server M Z R B O S X}
    {z at_ : Usize} {qtype : U16} {i : Usize} {row : responder.RecordRow}
    (cell : DnsEffect.Responder.Resolve.Node.At MI s z at_ qtype i row true) : i.val < s.records_len.val := by
  match cell with
  | .taken (lt := lt) .. => exact lt

/-- Where `node` puts a zone row keeps the invariant. -/
theorem node_put_inv (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : Inv MI config held .Answer s rp)
    {i : Usize} (hi : i.val < s.records_len.val) {fresh : Bool}
    {r : core.result.Result Unit responder.resolve.Full} {s1 : responder.Server M Z R B O S X}
    {rp1 : responder.write.Reply} (put : DnsEffect.Responder.Resolve.Node.Put MI s rp i fresh r s1 rp1) :
    (r = .Ok () → Inv MI config held .Answer s1 rp1) ∧ s1.zones_len = s.zones_len := by
  cases put with
  | add isFresh add =>
    have _hadd := add_inv MI hlaw hI .Answer le_rfl i .Own [] hi (fun a l h => by cases h)
      (addrRow_low _ (by simp [rank])) add
    exact ⟨fun _ => (_hadd.on_ok _ rfl).1, (Keeps.zones_len _hadd.moves.keeps)⟩
  | addFull isFresh add =>
    have _hadd := add_inv MI hlaw hI .Answer le_rfl i .Own [] hi (fun a l h => by cases h)
      (addrRow_low _ (by simp [rank])) add
    exact ⟨fun h => (by cases h), (Keeps.zones_len _hadd.moves.keeps)⟩
  | once notFresh once =>
    obtain ⟨-, hadd⟩ := add_once_inv MI hlaw hI i hi once
    have hmv := add_once_moves MI hlaw 0 _ s rp i (Nat.zero_le _) (stageLen_of MI hlaw s).choose_spec once
    exact ⟨hadd, (Keeps.zones_len hmv.keeps)⟩

/-- The walk of `node` over the zone rows keeps the invariant. -/
theorem node_walk_inv (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {z at_ : Usize} {qtype : U16} {fresh : Bool}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {added : I32} {i : Usize}
    {r : core.result.Result responder.resolve.Step responder.resolve.Full}
    {s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply}
    (w : DnsEffect.Responder.Resolve.Node.Walk MI z at_ qtype fresh s rp added i r s' rp') :
    Inv MI config held .Answer s rp → z.val < s.zones_len.val → StepOk MI config held s' rp' r := by
  match w with
  | .pass (rest := rest) .. => exact node_walk_inv MI hlaw rest
  | .put (cell := cell) (put := put) (rest := rest) .. =>
    intro hI hz
    obtain ⟨I1, hzl⟩ := node_put_inv MI hlaw hI (node_at_lt cell) put
    exact node_walk_inv MI hlaw rest (I1 rfl) (by rw [hzl]; exact hz)
  | .full .. => intro _ _; exact stepOk_err MI config held _ _ ()
  | .nodata (neg := neg) .. =>
    intro hI hz
    obtain ⟨-, hn1⟩ := negative_inv MI hlaw hI (by simp [rank]) z hz _ neg
    exact stepOk_doneOr MI (fun h => (hn1 h).1)
  | .answered (addl := addl) .. =>
    intro hI hz
    obtain ⟨-, hn1⟩ := additional_inv MI hlaw hI addl
    exact stepOk_doneOr MI hn1

theorem rdataFormat_cname (c : Nat) : Dns.rdataFormat 5 c = .cname := by
  unfold Dns.rdataFormat; simp [Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname]

/-- A held CNAME's RDATA is a valid name. -/
theorem cname_target {o : Dns.Bytes} {lim : Nat} {zs : List responder.ZoneRow} {row : responder.RecordRow}
    {y : Dns.RR} (hrow : DnsResponderStore.RowOk o lim zs row y) (hlim : lim ≤ o.length)
    (hk : row.kind = responder.store.CNAME) :
    ∃ t : Dns.Name, y.rdata = .cname t ∧ t.Valid ∧ y.type.val = Dns.RRType.cname := by
  obtain ⟨hty, -, -⟩ := DnsResponderStore.rrOf_fields hrow.rr
  have h5 : y.type.val = 5 := by rw [hty, DnsResponderStore.fin16_val, hk]; exact DnsResponderStore.CNAME_val
  obtain ⟨-, -, hfits, -⟩ := (DnsResponderStore.rowOk_rrFits hrow hlim).1
  rw [h5, rdataFormat_cname] at hfits
  cases hr : y.rdata
  case cname t => rw [hr] at hfits; exact ⟨t, rfl, hfits, h5⟩
  case fields f ns tl =>
    rw [hr] at hfits
    obtain ⟨-, hl, -⟩ := hfits
    simp [Dns.Wire.ExtLayout] at hl
  all_goals (rw [hr] at hfits; simp only [Dns.Wire.RData.Fits] at hfits)

/-- The name a CNAME row staged by `add` leads to: its RDATA, in the stage. -/
theorem cname_next (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {s s1 : responder.Server M Z R B O S X} {rp1 : responder.write.Reply}
    (hg : DnsResponderStore.StoreGood MI config s) (c d : Usize) (hil : c.val < (recordRows MI s).length)
    (hc : c.val < s.records_len.val) (y : Dns.RR)
    (hy : rrOf (octetsOf MI s) ((recordRows MI s)[c.val]'hil) = some y)
    (hk : ((recordRows MI s)[c.val]'hil).kind = responder.store.CNAME)
    (_hdl : d.val + ((recordRows MI s)[c.val]'hil).data_len.val = rp1.staged.val)
    (hat : ∀ st, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s1.arenas.stage = ok st →
      Dns.Wire.At (wireOf (st.val.take rp1.staged.val)) d.val (Dns.flatRData y.rdata)) :
    NameIn MI s1 rp1 d ((recordRows MI s)[c.val]'hil).data_len := by
  obtain ⟨hil', y', hrec, hrow⟩ := DnsResponderStore.row_view MI hlaw (hg.toW MI none) c hc
  rw [hrow.rr, Option.some.injEq] at hy; subst hy
  obtain ⟨t, ht, htv, -⟩ := cname_target hrow hg.sizes.octets hk
  have hdlen : (Dns.flatRData y'.rdata).length = ((recordRows MI s)[c.val]'hil).data_len.val := by
    have := congrArg List.length hrow.flat
    have hd := hrow.data
    have := hg.sizes.octets
    simp only [Dns.slice, List.length_take, List.length_drop] at *
    omega
  refine ⟨t, htv, ?_, fun st h => ?_⟩
  · rw [← hdlen, ht]; rfl
  · have := hat st h; rw [ht] at this; exact this

/-- `node`: the name's CNAME, then the name it leads to; or the RRs the
QTYPE selects there and their addresses, or NODATA. -/
theorem node_inv (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : Inv MI config held .Answer s rp)
    (z at_ len : Usize) (hz : z.val < s.zones_len.val) (hn : NameIn MI s rp at_ len) {r s' rp'}
    (h : responder.resolve.Server.node MI s rp z at_ len = ok (r, s', rp')) :
    StepOk MI config held s' rp' r := by
  have run := (DnsEffect.Responder.Resolve.node_effect MI s rp z at_ len r s' rp').mp h
  match run with
  | .cname (st := st) (c := c) (d := d) (view := view) (first := first) (add := add) (read := read) .. =>
    obtain ⟨m, hmv, -, hmat⟩ := hn
    obtain ⟨rest, hrest⟩ := drop_of_at (hmat st view)
    obtain ⟨hil, y, _hfas⟩ := first_at_some MI hlaw hI.good z st at_ _ m rest hmv hrest c first
    have hc := _hfas.in_records; have hy := _hfas.rr_eq; have hk := _hfas.kind_eq
    have _hadd := add_inv MI hlaw hI .Answer le_rfl c .Own [] hc (fun a l h => by cases h)
      (addrRow_low _ (by simp [rank])) add
    obtain ⟨I1, added⟩ := _hadd.on_ok d rfl
    match added with
    | .mk (y := y') (rr := hy') (data_end := hdl) (data_at := hat) .. =>
    rw [_hadd.moves.keeps.record] at read
    obtain ⟨hil2, -, hrec, -⟩ := DnsResponderStore.row_view MI hlaw (hI.good.toW MI none) c hc
    rw [hrec, ok.injEq] at read
    subst read
    rw [hy, Option.some.injEq] at hy'
    subst hy'
    refine ⟨fun h => (by cases h), fun a l hal => ?_, fun _ _ h => (by cases h)⟩
    simp only [core.result.Result.Ok.injEq, responder.resolve.Step.Next.injEq] at hal
    obtain ⟨rfl, rfl⟩ := hal
    exact ⟨I1, cname_next MI hlaw hI.good c _ hil hc y hy (hk _ rfl) hdl hat⟩
  | .cnameFull .. => exact stepOk_err MI config held _ _ ()
  | .noCname (walk := walk) .. => exact node_walk_inv MI hlaw walk hI hz
  | .data (walk := walk) .. => exact node_walk_inv MI hlaw walk hI hz

theorem nameIn_owner {MI : responder.Memory M Z R B O S X} {s : responder.Server M Z R B O S X}
    {rp : responder.write.Reply} {a l : Usize} (h : NameIn MI s rp a l) :
    ∃ m : Dns.Name, ∀ a' l', responder.resolve.Owner.Staged a l = .Staged a' l' → m.Valid ∧
      l'.val = m.flat.length ∧ ∀ st, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st →
        Dns.Wire.At (wireOf (st.val.take rp.staged.val)) a'.val m.flat := by
  obtain ⟨m, hv, hl, hat⟩ := h
  exact ⟨m, fun a' l' he => by
    simp only [responder.resolve.Owner.Staged.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨hv, hl, hat⟩⟩

/-- The walk of `wildcard` keeps the invariant; the CNAME target it goes on
to follow is a name in the stage. -/
theorem wildcard_walk_inv (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {z at_ len star : Usize} {qtype wanted : U16} {cname : Bool}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {next : Option (Usize × Usize)}
    {added : I32} {i : Usize} {r : core.result.Result responder.resolve.Step responder.resolve.Full}
    {s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply}
    (w : DnsEffect.Responder.Resolve.Wildcard.Walk MI z at_ len star qtype wanted cname s rp next added i r s' rp') :
    Inv MI config held .Answer s rp → z.val < s.zones_len.val → NameIn MI s rp at_ len →
      (∀ a l, next = some (a, l) → NameIn MI s rp a l) → StepOk MI config held s' rp' r := by
  match w with
  | .pass (rest := rest) .. => exact wildcard_walk_inv MI hlaw rest
  | .added (s := s) (reply := rp) (next := next) (i := i) (d := d) (row := row) (cell := cell) (add := add)
      (rest := rest) .. =>
    have ih := wildcard_walk_inv MI hlaw (config := config) (held := held) rest
    intro hI hz hat hnext
    obtain ⟨hi, hrow⟩ := wild_at_read cell
    obtain ⟨hil2, -, hrec, -⟩ := DnsResponderStore.row_view MI hlaw (hI.good.toW MI none) i hi
    rw [hrec, ok.injEq] at hrow
    subst hrow
    obtain ⟨m, hown⟩ := nameIn_owner hat
    have _hadd := add_inv MI hlaw hI .Answer le_rfl i _ m hi hown (addrRow_low _ (by simp [rank])) add
    have hm1 := _hadd.moves
    obtain ⟨I1, added⟩ := _hadd.on_ok d rfl
    match added with
    | .mk (hil := hil) (y := y) (rr := hy) (data_end := hdl) (data_at := hat1) =>
    refine ih I1 (by rw [(Keeps.zones_len hm1.keeps)]; exact hz) (hat.moves hm1 hlaw) ?_
    intro a l hal
    unfold DnsEffect.Responder.Resolve.nextOf at hal
    split at hal
    · rename_i hc
      simp only [Option.some.injEq, Prod.mk.injEq] at hal
      obtain ⟨rfl, rfl⟩ := hal
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      exact cname_next MI hlaw hI.good i d hil hi y hy hc.1.1 hdl hat1
    · exact (hnext a l hal).moves hm1 hlaw
  | .full .. => intro _ _ _ _; exact stepOk_err MI config held _ _ ()
  | .follow .. =>
    intro hI hz hat hnext
    refine ⟨fun h => (by cases h), fun a l hal => ?_, fun _ _ h => (by cases h)⟩
    simp only [core.result.Result.Ok.injEq, responder.resolve.Step.Next.injEq] at hal
    obtain ⟨rfl, rfl⟩ := hal
    exact ⟨hI, hnext _ _ rfl⟩
  | .nodata (neg := neg) .. =>
    intro hI hz _ _
    obtain ⟨-, hn1⟩ := negative_inv MI hlaw hI (by simp [rank]) z hz _ neg
    exact stepOk_doneOr MI (fun h => (hn1 h).1)
  | .answered (addl := addl) .. =>
    intro hI hz _ _
    obtain ⟨-, hn1⟩ := additional_inv MI hlaw hI addl
    exact stepOk_doneOr MI hn1

/-! ## Staging names -/

theorem moves_mono {MI : responder.Memory M Z R B O S X} {k k' : Nat} {s s' : responder.Server M Z R B O S X}
    {rp rp' : responder.write.Reply} (h : Moves MI k s rp s' rp') (hk : k' ≤ k) : Moves MI k' s rp s' rp' :=
  {
    keeps := h.keeps.mono hk,
    staged := le_trans hk h.staged,
    qname_len := h.qname_len,
    echo := h.echo,
    qtype := h.qtype,
    qclass := h.qclass,
    opt := h.opt,
    any := h.any,
    room := h.room }

/-- A step that rewrites only the stage, keeps its staged octets and stages
no fewer, and changes only how many octets are staged, keeps the
invariant. -/
theorem inv_restage {MI : responder.Memory M Z R B O S X} (_hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {ph : responder.resolve.Part}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : Inv MI config held ph s rp)
    (t : S) (i : Usize) (hm : Moves MI rp.staged.val s rp { s with arenas := { s.arenas with stage := t } }
      { rp with staged := i })
    (hle : ∀ st, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st → i.val ≤ st.length) :
    Inv MI config held ph { s with arenas := { s.arenas with stage := t } } { rp with staged := i } := by
  have _hs4 := hI; have hg := _hs4.good; have hd := _hs4.data; obtain ⟨L, hR319⟩ := _hs4.rows; have hb := hR319.built; have hf := hR319.allFrom; have ho := hR319.isOpen
  obtain ⟨hg', hd'⟩ := keeps_good MI hm.keeps hg
  have hb' : Built MI { s with arenas := { s.arenas with stage := t } } { rp with staged := i } L := by
    obtain ⟨st, rows, _hba⟩ := hb
    have hst := _hba.stage_ref; have hrows := _hba.sections_ref; have hstg := _hba.staged_le; have hA := _hba.answers_len
    have hN := _hba.authorities_len; have hG := _hba.glue_len; have hE := _hba.extra_len; have hcnt := _hba.sections_fit
    have fA := _hba.answers_flat; have fN := _hba.authorities_flat; have fG := _hba.glue_flat; have fE := _hba.extra_flat
    obtain ⟨st', hst', hl, htk⟩ := hm.keeps.stage hst
    have hi := hm.staged
    have hp : st.val.take rp.staged.val <+: st'.val.take i.val := by
      rw [← htk]
      have : st'.val.take rp.staged.val = (st'.val.take i.val).take rp.staged.val := by
        rw [List.take_take, Nat.min_eq_left (by simpa using hi)]
      rw [this]; exact List.take_prefix _ _
    exact ⟨st', rows, {
        stage_ref := hst',
        sections_ref := hrows,
        staged_le := (by rw [hl]; exact hle st hst),
        answers_len := hA,
        authorities_len := hN,
        glue_len := hG,
        extra_len := hE,
        sections_fit := hcnt,
        answers_flat := forall₂_prefix hp fA,
        authorities_flat := forall₂_prefix hp fN,
        glue_flat := forall₂_prefix hp fG,
        extra_flat := forall₂_prefix hp fE }⟩
  exact Inv.frame hI [.server .stage, .reply .staged] (by resp_inv_same) (by
    intro f htf; cases f <;> simp [RespInvFld.Touched, RespInvFld.reads] at htf
    · exact hg'
    · exact ⟨L, hb', hf, ho⟩)

/-- `stage_again` rewrites only the stage, and only how many octets are
staged. -/
theorem stage_again_shape (MI : responder.Memory M Z R B O S X) (_hlaw : DnsResponderArena.MemoryLawful MI)
    (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (fr len : Usize)
    {o : Option Usize} {s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply}
    (h : responder.write.Server.stage_again MI s rp fr len = ok (o, s', rp')) :
    ∃ t, s' = { s with arenas := { s.arenas with stage := t } } ∧
      ((o = none ∧ rp' = rp) ∨ ∃ i : Usize, o = some rp.staged ∧ rp' = { rp with staged := i }) := by
  cases (DnsEffect.Responder.Write.stage_again_effect MI s rp fr len o s' rp').mp h with
  | copied => exact ⟨_, rfl, Or.inr ⟨_, rfl, rfl⟩⟩
  | refused => exact ⟨_, rfl, Or.inl ⟨rfl, rfl⟩⟩

theorem stage_shape (MI : responder.Memory M Z R B O S X) (_hlaw : DnsResponderArena.MemoryLawful MI)
    (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (x : Slice U8) (fr len : Usize)
    {o : Option Usize} {s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply}
    (h : responder.write.Server.stage MI s rp x fr len = ok (o, s', rp')) :
    ∃ t, s' = { s with arenas := { s.arenas with stage := t } } ∧
      ((o = none ∧ rp' = rp) ∨ ∃ i : Usize, o = some rp.staged ∧ rp' = { rp with staged := i }) := by
  cases (DnsEffect.Responder.Write.stage_effect MI s rp x fr len o s' rp').mp h with
  | copied view copy grown => exact ⟨_, rfl, Or.inr ⟨_, rfl, rfl⟩⟩
  | refused view copy => exact ⟨_, rfl, Or.inl ⟨rfl, rfl⟩⟩

theorem reply_staged_self (rp : responder.write.Reply) : ({ rp with staged := rp.staged } : responder.write.Reply) = rp := rfl

/-- `stage` or `stage_again` keeps the invariant. -/
theorem inv_staged {MI : responder.Memory M Z R B O S X} (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {ph : responder.resolve.Part}
    {s s' : responder.Server M Z R B O S X} {rp rp' : responder.write.Reply} (hI : Inv MI config held ph s rp)
    {o : Option Usize}
    (hshape : ∃ t, s' = { s with arenas := { s.arenas with stage := t } } ∧
      ((o = none ∧ rp' = rp) ∨ ∃ i : Usize, o = some rp.staged ∧ rp' = { rp with staged := i }))
    (hm : Moves MI rp.staged.val s rp s' rp')
    (hle : ∀ a, o = some a → ∀ st, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st →
      rp'.staged.val ≤ st.length) :
    Inv MI config held ph s' rp' := by
  obtain ⟨t, rfl, hc⟩ := hshape
  rcases hc with ⟨ho, hrp⟩ | ⟨i, ho, hrp⟩
  · rw [hrp] at hm ⊢
    have hle' : ∀ st, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st →
        rp.staged.val ≤ st.length := by
      intro st hst
      obtain ⟨L, hR409⟩ := hI.rows; obtain ⟨st0, rows, _hba⟩ := hR409.built
      have hst' := _hba.stage_ref; have hstg := _hba.staged_le
      rw [hst, ok.injEq] at hst'; subst hst'; exact hstg
    exact inv_restage hlaw hI t rp.staged hm hle'
  · rw [hrp] at hm hle ⊢
    exact inv_restage hlaw hI t i hm (hle _ ho)

/-! ## Names that do not exist -/

/-- `nxdomain`: NXDOMAIN with the zone's SOA (Blocked for a blocked name), or
the name handed back. -/
theorem nxdomain_inv (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : Inv MI config held .Answer s rp)
    (z at_ len : Usize) (hz : z.val < s.zones_len.val) (hn : NameIn MI s rp at_ len) (ask : responder.Ask)
    {r s' rp'} (h : responder.resolve.Server.nxdomain MI s rp z at_ len ask = ok (r, s', rp')) :
    StepOk MI config held s' rp' r := by
  cases (DnsEffect.Responder.Resolve.nxdomain_effect MI s rp z at_ len ask r s' rp').mp h with
  | blocked view isBlocked neg =>
    obtain ⟨-, hn1⟩ := negative_inv MI hlaw (hI.head rp.rcode rp.aa true) (by simp [rank]) z hz _ neg
    exact stepOk_doneOr MI (fun h => (hn1 h).1)
  | missing view notBlocked asks =>
    exact ⟨fun h => (by cases h), fun _ _ h => (by cases h), fun _ _ h => (by cases h; exact hn)⟩
  | negative view notBlocked never neg =>
    obtain ⟨-, hn1⟩ := negative_inv MI hlaw hI (by simp [rank]) z hz _ neg
    exact stepOk_doneOr MI (fun h => (hn1 h).1)

theorem stage_le {MI : responder.Memory M Z R B O S X} {s : responder.Server M Z R B O S X} {L : Nat}
    (hL : StageLen MI s L) {n : Nat} (h : n ≤ L) :
    ∀ st, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st → n ≤ st.length :=
  fun st hst => by rw [hL st hst]; exact h

/-- What `closest` stages, the wildcard's name at the closest encloser,
keeps: the invariant, the name in the stage, the zones; and the reply with
the staged octets put back keeps the invariant too. -/
structure ClosestStaged (MI : responder.Memory M Z R B O S X) (config : responder.Config)
    (held : List Dns.RR) (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (z at_ len : Usize)
    (s2 : responder.Server M Z R B O S X) (rp2 : responder.write.Reply) : Prop where
  inv : Inv MI config held .Answer s2 rp2
  named : NameIn MI s2 rp2 at_ len
  zone : z.val < s2.zones_len.val
  back : { rp2 with staged := rp.staged } = rp
  back_inv : Inv MI config held .Answer s2 rp
  back_named : NameIn MI s2 rp at_ len

theorem closest_staged (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : Inv MI config held .Answer s rp)
    {z at_ len : Usize} (hz : z.val < s.zones_len.val) (hn : NameIn MI s rp at_ len) {ancestor : Usize}
    {s2 : responder.Server M Z R B O S X} {rp2 : responder.write.Reply}
    (staged : DnsEffect.Responder.Resolve.Closest.Staged MI s rp ancestor true s2 rp2) :
    ClosestStaged MI config held s rp z at_ len s2 rp2 := by
  match staged with
  | .staged (s1 := s1) (reply1 := rp1) (stage := stage) (again := again) .. =>
    obtain ⟨Ls, hLs⟩ := stageLen_of MI hlaw s
    obtain ⟨hm1, ho1, -⟩ := stage_len_moves MI hlaw s rp _ _ _ rp.staged.val le_rfl Ls hLs stage
    have hsh1 := stage_shape MI hlaw s rp _ _ _ stage
    have I1 := inv_staged hlaw hI hsh1 hm1
      (fun a ha => stage_le hLs (by rw [(ho1 a ha).2.1]; exact (ho1 a ha).2.2))
    have hL1 := hm1.keeps.stageLen hLs hlaw
    obtain ⟨hm2, ho2, -⟩ := stage_again_moves MI hlaw s1 rp1 _ _ rp1.staged.val le_rfl Ls hL1 again
    have hsh2 := stage_again_shape MI hlaw s1 rp1 _ _ again
    have I2 := inv_staged hlaw I1 hsh2 hm2
      (fun a ha => stage_le hL1 (by rw [(ho2 a ha).2.1]; exact (ho2 a ha).2.2))
    have hn2 := (hn.moves hm1 hlaw).moves hm2 hlaw
    have hm12 := hm1.trans (moves_mono hm2 hm1.staged)
    have hz2 : z.val < s2.zones_len.val := by rw [(Keeps.zones_len hm12.keeps)]; exact hz
    obtain ⟨t1, hs1, hc1⟩ := hsh1
    obtain ⟨t2, hs2, hc2⟩ := hsh2
    have e : ({ rp2 with staged := rp.staged } : responder.write.Reply) = rp := by
      rcases hc1 with ⟨-, e1⟩ | ⟨i1, -, e1⟩ <;> rcases hc2 with ⟨-, e2⟩ | ⟨i2, -, e2⟩ <;>
        rw [e2, e1]
    have es : s2 = { s with arenas := { s.arenas with stage := t2 } } := by rw [hs2, hs1]
    have hm2' : Moves MI rp.staged.val s rp { s with arenas := { s.arenas with stage := t2 } }
        { rp with staged := rp.staged } := by
      rw [← es]
      exact Moves.ofKeeps hm12.keeps le_rfl
    have I3 := inv_restage hlaw hI t2 rp.staged hm2' (fun st hst => by
      obtain ⟨L, hR410⟩ := hI.rows; obtain ⟨st0, rows, _hba⟩ := hR410.built
      have hst' := _hba.stage_ref; have hstg := _hba.staged_le
      rw [hst, ok.injEq] at hst'; subst hst'; exact hstg)
    have hn3 := hn.moves hm2' hlaw
    rw [← es] at I3 hn3
    exact { inv := I2, named := hn2, zone := hz2, back := e, back_inv := I3, back_named := hn3 }

/-- `closest`: the wildcard below the closest encloser, or NXDOMAIN. -/
theorem closest_inv (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : Inv MI config held .Answer s rp)
    (z : Usize) (hz : z.val < s.zones_len.val) (nm : Usize × Usize) (hn : NameIn MI s rp nm.1 nm.2)
    (ancestor : Usize) (ask : responder.Ask) {r s' rp'}
    (h : responder.resolve.Server.closest MI s rp z nm ancestor ask = ok (r, s', rp')) :
    StepOk MI config held s' rp' r := by
  obtain ⟨at_, len⟩ := nm
  cases (DnsEffect.Responder.Resolve.closest_effect MI s rp z at_ len ancestor ask r s' rp').mp h with
  | full staged => exact stepOk_err MI config held _ _ ()
  | wildcard staged view held wild =>
    have cs := closest_staged MI hlaw hI hz hn staged
    match (DnsEffect.Responder.Resolve.wildcard_effect MI _ _ z at_ len rp.staged r s' rp').mp wild with
    | .mk (walk := walk) .. => exact wildcard_walk_inv MI hlaw walk cs.inv cs.zone cs.named (fun _ _ h => by cases h)
  | nxdomain staged view notHeld nx =>
    have cs := closest_staged MI hlaw hI hz hn staged
    rw [cs.back] at nx
    exact nxdomain_inv MI hlaw cs.back_inv z at_ len cs.zone cs.back_named ask nx

/-- The walk of `absent` up the name's ancestors. -/
theorem absent_walk_inv (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : Inv MI config held .Answer s rp)
    {z at_ len : Usize} (hz : z.val < s.zones_len.val) (hat : NameIn MI s rp at_ len) {ask : responder.Ask}
    {st : Slice U8} {labels j : Usize} {r : core.result.Result responder.resolve.Step responder.resolve.Full}
    {s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply}
    (w : DnsEffect.Responder.Resolve.Absent.Walk MI s rp z at_ len ask st labels j r s' rp') :
    StepOk MI config held s' rp' r := by
  match w with
  | .up (rest := rest) .. => exact absent_walk_inv MI hlaw hI hz hat rest
  | .closest (found := found) .. => exact closest_inv MI hlaw hI z hz (at_, len) hat _ ask found
  | .none (nx := nx) .. => exact nxdomain_inv MI hlaw hI z at_ len hz hat ask nx

/-- `absent`: the closest encloser's wildcard, or NXDOMAIN. -/
theorem absent_inv (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : Inv MI config held .Answer s rp)
    (z at_ len : Usize) (hz : z.val < s.zones_len.val) (hat : NameIn MI s rp at_ len) (ask : responder.Ask)
    {r s' rp'} (h : responder.resolve.Server.absent MI s rp z at_ len ask = ok (r, s', rp')) :
    StepOk MI config held s' rp' r := by
  cases (DnsEffect.Responder.Resolve.absent_effect MI s rp z at_ len ask r s' rp').mp h with
  | mk view count walk => exact absent_walk_inv MI hlaw hI hz hat walk


end DnsResponderLookupBuilt
