import DnsEngine.Top.Acceptance.Fixtures

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsEngineAcceptance

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-! ## Helper lemmas for witnesses and refutations -/



/-- A scratch table with no chains. -/
def emptyScratch : fictionet_proto_dns.dns_message.Scratch :=
  ⟨⟨Array.repeat 16384#usize 0#u16, 0#usize⟩⟩

def rootNameBytes : Array U8 255#usize := Array.repeat 255#usize 0#u8

/-- The question for the root, A, IN. -/
def rootQuestion : Question :=
  { sampleLookup.question with
    «name» := { names.Name.ROOT with len := 1#u8, wire := rootNameBytes }
    qtype := 1#u16
    qclass := 1#u16 }

/-- 600 zero octets. -/
def zeros600 : Slice U8 := sl (List.replicate 600 0#u8) (by rw [List.length_replicate]; scalar_tac)

theorem zeros600_val : zeros600.val = List.replicate 600 0#u8 := sl_val _ _

theorem zeros600_len : zeros600.length = 600 := by
  show zeros600.val.length = 600
  rw [zeros600_val, List.length_replicate]

theorem zeros600_max : zeros600.length + 65600 ≤ Usize.max := by
  rw [zeros600_len]; scalar_tac

/-- 600 octets are more than a UDP request without a learned payload size may carry. -/
theorem zeros600_not_fits :
    ¬ Dns.UdpRequestFits none
      ((zeros600.val.map (fun b : Std.U8 => UInt8.ofBitVec b.bv)).take (600#usize).val) := by
  have hl : ((List.replicate 600 0#u8).map (fun b : Std.U8 => UInt8.ofBitVec b.bv)).take
      (600#usize).val = ((List.replicate 600 0#u8).map (fun b : Std.U8 => UInt8.ofBitVec b.bv)).take
      600 := rfl
  rw [zeros600_val, hl]
  unfold Dns.UdpRequestFits
  rintro (h | ⟨n, hn, -⟩)
  · rw [List.length_take, List.length_map, List.length_replicate] at h
    omega
  · cases hn


/-- A standard query (OPCODE 0, RD) with two questions for the root, A, IN. -/
def multiQdBytes : List U8 :=
  [0x12#u8, 0x34#u8, 0x01#u8, 0x00#u8, 0x00#u8, 0x02#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8,
   0#u8, 0#u8, 1#u8, 0#u8, 1#u8,
   0#u8, 0#u8, 1#u8, 0#u8, 1#u8]

def multiQdSl : Slice U8 := sl multiQdBytes (by simp [multiQdBytes]; scalar_tac)

def rootA : Dns.Question := ⟨[], ⟨1, by decide⟩, ⟨1, by decide⟩⟩

def multiQdMsg : Dns.Message where
  header := Dns.decodeHeader (multiQdBytes.map (fun b : U8 => UInt8.ofBitVec b.bv))
  question := [rootA, rootA]
  answer := []
  authority := []
  additional := []

/-- `d` is `.ok t`, as a test the kernel can run. -/
def okIs {ε α : Type} [DecidableEq α] (d : Except ε α) (t : α) : Bool :=
  match d with
  | .ok m => decide (m = t)
  | .error _ => false

theorem of_okIs {ε α : Type} [DecidableEq α] {d : Except ε α} {t : α} (h : okIs d t = true) :
    d = .ok t := by
  unfold okIs at h
  split at h <;> simp_all

theorem multiQd_decode :
    Dns.decode (multiQdSl.val.map (fun b : U8 => UInt8.ofBitVec b.bv)) = .ok multiQdMsg := by
  rw [show multiQdSl.val = multiQdBytes from sl_val _ _]
  exact of_okIs (by decide +kernel)


theorem ok_of_wp {α : Type _} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

theorem ite_t {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by
  split <;> [rfl; contradiction]

theorem ite_f {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by
  split <;> [contradiction; rfl]

theorem bind_eq {α β : Type} (x : α) (f : α → Result β) :
    (do let y ← ok x; f y) = f x :=
  bind_tc_ok x f

theorem bind_step {α β : Type} {m : Result α} {x : α} {f : α → Result β} {r : Result β}
    (hm : m = ok x) (hf : f x = r) : (do let y ← m; f y) = r := by
  rw [hm]
  exact (bind_tc_ok x f).trans hf

theorem ite_step_t {α : Type} {c : Prop} [Decidable c] {a b r : α}
    (hc : c) (ha : a = r) : (if c then a else b) = r := by
  split <;> [exact ha; contradiction]

theorem ite_step_f {α : Type} {c : Prop} [Decidable c] {a b r : α}
    (hc : ¬ c) (hb : b = r) : (if c then a else b) = r := by
  split <;> [contradiction; exact hb]

theorem usize_add_eq (a b c : Usize) (h : a.val + b.val = c.val) :
    a + b = ok c := by
  obtain ⟨z, hz, hzv⟩ := ok_of_wp (UScalar.add_spec (x := a) (y := b) (by scalar_tac))
  have : z = c := UScalar.eq_of_val_eq (by omega)
  rwa [this] at hz

theorem usize_sub_eq (a b c : Usize) (h : b.val ≤ a.val) (hc : a.val - b.val = c.val) :
    a - b = ok c := by
  obtain ⟨z, hz, hzv⟩ := ok_of_wp (UScalar.sub_spec (x := a) (y := b) (by scalar_tac))
  have : z = c := UScalar.eq_of_val_eq (by omega)
  rwa [this] at hz

theorem u64_add_eq (a b c : U64) (h : a.val + b.val = c.val) :
    a + b = ok c := by
  obtain ⟨z, hz, hzv⟩ := ok_of_wp (UScalar.add_spec (x := a) (y := b) (by scalar_tac))
  have : z = c := UScalar.eq_of_val_eq (by omega)
  rwa [this] at hz

theorem u64_sub_eq (a b c : U64) (h : b.val ≤ a.val) (hc : a.val - b.val = c.val) :
    a - b = ok c := by
  obtain ⟨z, hz, hzv⟩ := ok_of_wp (UScalar.sub_spec (x := a) (y := b) (by scalar_tac))
  have : z = c := UScalar.eq_of_val_eq (by omega)
  rwa [this] at hz

theorem u64_mul_eq (a b c : U64) (h : a.val * b.val = c.val) :
    a * b = ok c := by
  obtain ⟨z, hz, hzv⟩ := ok_of_wp (UScalar.mul_spec (x := a) (y := b) (by scalar_tac))
  have : z = c := UScalar.eq_of_val_eq (by omega)
  rwa [this] at hz

theorem u64_shr0_eq (k : Usize) (hk : k.val < 64) : (0#u64 : U64) >>> k = ok 0#u64 := by
  obtain ⟨z, hz, hzv, -⟩ := ok_of_wp (UScalar.ShiftRight_spec (x := 0#u64) (y := k) (by scalar_tac))
  have : z = 0#u64 := UScalar.eq_of_val_eq (by simpa using hzv)
  rwa [this] at hz

theorem array_make1_idx0 {T : Type} (x : T) (h : [x].length = (1#usize).val) :
    (Array.make 1#usize [x] h).index_usize 0#usize = ok x := by
  simp [Array.index_usize, Slice.index_usize, Array.make_val]

theorem array_make2_idx0 {T : Type} (x y : T) (h : [x, y].length = (2#usize).val) :
    (Array.make 2#usize [x, y] h).index_usize 0#usize = ok x := by
  simp [Array.index_usize, Slice.index_usize, Array.make_val]

theorem ep_same_self (e : Endpoint) : Endpoint.same e e = ok true := by
  obtain ⟨r, hr, hiff, -⟩ := DnsEngineConfig.endpoint_same_addr_rfc e e
  have hrt : r = true := hiff.mpr rfl
  subst hrt
  unfold Endpoint.same; simp [hr]

theorem udp_route_same_self (l r : Endpoint) :
    Route.same (.Udp l r) (.Udp l r) = ok true := by
  unfold Route.same
  simp [ep_same_self l, ep_same_self r]

theorem exLowerN_valid : Dns.Name.Valid exLowerN :=
  ⟨by simp [exLowerN, Dns.Label.Valid], by decide⟩

theorem exUpperN_valid : Dns.Name.Valid exUpperN :=
  ⟨by simp [exUpperN, Dns.Label.Valid], by decide⟩

theorem wwwExN_valid : Dns.Name.Valid wwwExN :=
  ⟨by simp [wwwExN, Dns.Label.Valid], by decide⟩

theorem queue_new_ok (T : Type) (N : Usize) :
    ∃ q, fictionet_core.queue.Queue.new T N = ok q := by
  have hfn := core.array.from_fn.spec_stateless N
    (fictionet_core.queue.Queue.new.closure.Insts.CoreOpsFunctionFnMutTupleUsizeOption T N)
    () (post := fun _ r => r.2 = ())
    (fun i _ => by simp [fictionet_core.queue.Queue.new.closure.Insts.CoreOpsFunctionFnMutTupleUsizeOption,
      fictionet_core.queue.Queue.new.closure.Insts.CoreOpsFunctionFnMutTupleUsizeOption.call_mut])
    (fun _ _ h => h)
  obtain ⟨a, ha, -⟩ := ok_of_wp hfn
  unfold fictionet_core.queue.Queue.new
  simp [ha]

theorem slots_new_ok {T : Type} (N : Usize) (inst : core.marker.Copy T) (empty : T) :
    ∃ s, slots.Slots.new N inst empty = ok s := by
  have hfn := core.array.from_fn.spec_stateless N
    (slots.Slots.new.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU16 N inst)
    () (post := fun _ r => r.2 = ())
    (fun i _ => by simp [slots.Slots.new.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU16,
      slots.Slots.new.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU16.call_mut, lift, bind_ok])
    (fun _ _ h => h)
  obtain ⟨a, ha, -⟩ := ok_of_wp hfn
  unfold slots.Slots.new
  simp [ha]

theorem queue_push_empty_ok {T : Type} (item : T) :
    ∃ q, fictionet_core.queue.Queue.push (emptyQueue T 1#usize) item =
      ok (core.result.Result.Ok (), q) := by
  have h1 : (1#usize).val = 1 := by scalar_tac
  have hholds : QueueProofs.Holds (emptyQueue T 1#usize) ([] : List T) := by
    refine ⟨rfl, by simp, ⟨fun _ => by simp [emptyQueue], ?_⟩, fun k hk => by simp at hk⟩
    intro k _ hk
    have hk0 : k = 0 := by omega
    subst hk0
    simp [emptyQueue, QueueProofs.pos, Array.repeat_val]
  obtain ⟨r, q', hpush, hcase⟩ := QueueProofs.push_spec (emptyQueue T 1#usize) [] hholds item
  rcases hcase with ⟨_, rfl, _⟩ | ⟨hle, _, _⟩
  · exact ⟨q', hpush⟩
  · exfalso; simp at hle

theorem sampleCfg_tables_valid : Config.tables_valid sampleCfg = ok true := by
  have h01 : 0#usize + 1#usize = ok 1#usize := usize_add_eq 0#usize 1#usize 1#usize rfl
  have honp : table.any table.OnPort.Insts.Fictionet_engine_dnsTableTestEndpoint
      sampleCfg.sources 1#usize 0#u16 = ok false := by
    unfold table.any table.any_loop
    simp [sampleCfg, Array.index_usize, Slice.index_usize, ep53,
      table.OnPort.Insts.Fictionet_engine_dnsTableTestEndpoint,
      table.OnPort.Insts.Fictionet_engine_dnsTableTestEndpoint.test, h01]
    unfold table.any_loop; simp
  have haddr : Address.is_of addr192 ep53 = ok true := by
    obtain ⟨r, hr, hiff, -⟩ := DnsEngineConfig.endpoint_same_addr_rfc
      { Endpoint.ZERO with addr := addr192.addr, wide := addr192.wide } ep53
    have hrt : r = true := hiff.mpr rfl
    subst hrt
    unfold Address.is_of; exact hr
  -- The foreign test `tables_valid` builds: the unicast addresses and their count.
  have hfor : ∀ f : table.Foreign 1#usize, f.unicast = sampleCfg.unicast → f.count = 1#usize →
      table.any (table.Foreign.Insts.Fictionet_engine_dnsTableTestEndpoint 1#usize)
        sampleCfg.sources 1#usize f = ok false := by
    intro f hfu hfc
    obtain ⟨u, c⟩ := f
    simp only at hfu hfc
    subst hfu hfc
    unfold table.any table.any_loop
    simp only [show (0#usize < 1#usize) by decide, ↓reduceIte,
      show Array.index_usize sampleCfg.sources 0#usize = ok ep53 by
        simp [sampleCfg, Array.index_usize, Slice.index_usize], bind_ok,
      table.Foreign.Insts.Fictionet_engine_dnsTableTestEndpoint,
      table.Foreign.Insts.Fictionet_engine_dnsTableTestEndpoint.test]
    have hin : table.any table.AddressOf.Insts.Fictionet_engine_dnsTableTestAddress
        sampleCfg.unicast 1#usize ep53 = ok true := by
      unfold table.any table.any_loop
      simp [sampleCfg, Array.index_usize, Slice.index_usize,
        table.AddressOf.Insts.Fictionet_engine_dnsTableTestAddress,
        table.AddressOf.Insts.Fictionet_engine_dnsTableTestAddress.test, haddr]
    simp only [hin, bind_ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte, h01]
    unfold table.any_loop; simp
  unfold Config.tables_valid
  simp only [show sampleCfg.source_count = 1#usize from rfl,
    show sampleCfg.unicast_count = 1#usize from rfl,
    honp, hfor, bind_ok, Bool.false_eq_true, ↓reduceIte]

theorem sampleCfg_new_exists :
    ∃ eng : Dns 1#usize 1#usize 1#usize 1#usize 1#usize 1#usize 1#usize,
      Dns.new 1#usize 1#usize 1#usize 1#usize 1#usize sampleCfg = ok (some eng) := by
  obtain ⟨q, hq⟩ := queue_new_ok Queued 1#usize
  obtain ⟨p, hp⟩ : ∃ p, lookup.empty 1#usize 1#usize = ok p := ⟨_, by unfold lookup.empty; rfl⟩
  obtain ⟨s, hs⟩ := slots_new_ok 1#usize (Pending.Insts.CoreMarkerCopy 1#usize 1#usize) p
  obtain ⟨s1, hs1⟩ := slots_new_ok 1024#usize Rtt.Insts.CoreMarkerCopy Rtt.ZERO
  have hmul : (1#u64 : U64) * 1#u64 = ok 1#u64 := u64_mul_eq 1#u64 1#u64 1#u64 rfl
  have hadd : (1#u64 : U64) + 1#u64 = ok 2#u64 := u64_add_eq 1#u64 1#u64 2#u64 rfl
  have h1c64 : (UScalar.cast .U64 1#u32 : U64) = 1#u64 := UScalar.eq_of_val_eq (by scalar_tac)
  have h1u64 : (UScalar.cast .U64 1#usize : U64) = 1#u64 := UScalar.eq_of_val_eq (by scalar_tac)
  unfold Dns.new
  rw [sampleCfg_tables_valid]
  simp only [show sampleCfg.work_limit = 1#u32 from rfl,
    show sampleCfg.max_retained = 1#u64 from rfl,
    show sampleCfg.max_lookups = 1#u32 from rfl,
    show sampleCfg.udp_receive = 1232#u16 from rfl,
    show sampleCfg.udp_minimum = 2000#u32 from rfl,
    show sampleCfg.no_history = 5000#u32 from rfl,
    show sampleCfg.retry_limit = 2#u32 from rfl,
    show sampleCfg.tcp_wait = 5000#u64 from rfl,
    show sampleCfg.source_count = 1#usize from rfl,
    show sampleCfg.excluded_count = 1#usize from rfl,
    show sampleCfg.unicast_count = 1#usize from rfl,
    CLOCK_LIMIT, HIGH_PORTS, lift, bind_ok, bind_tc_ok,
    h1c64, h1u64, hmul, hadd, hq, hp, hs, hs1,
    show ¬ (1#u32 = 0#u32) by decide, show ¬ (2#u32 = 0#u32) by decide, show ¬ (1#u64 = 0#u64) by decide,
    show ¬ (1232#u16 < 512#u16) by decide, show ¬ (1#u64 > 1#u64) by decide,
    show ¬ (1#usize > 64#usize) by decide,
    show ¬ (2000#u32 < 2000#u32) by decide, show ¬ (2000#u32 > 5000#u32) by decide,
    show ¬ (5000#u32 < 5000#u32) by decide, show ¬ (5000#u32 > 10000#u32) by decide,
    show ¬ (5000#u64 = 0#u64) by decide, show ¬ (5000#u64 >= 4611686018427387904#u64) by decide,
    show ¬ (1#usize > 1#usize) by decide,
    show ¬ (1#u64 >= 64512#u64) by decide,
    show ¬ (2#u64 >= 64512#u64) by decide,
    decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  exact ⟨_, rfl⟩

theorem rootNm_valid : names.Name.valid rootNm = ok true := by
  obtain ⟨r, hr, hiff⟩ := DnsEngineNames.name_valid_rfc rootNm
  have htake : (rootNm.wire.val.take rootNm.len.val).map (fun b : Std.U8 => UInt8.ofBitVec b.bv) =
      Dns.Name.flat [] := by
    have hrw : rootNm.wire.val = 0#u8 :: List.replicate 254 0#u8 := by
      unfold rootNm rootWire
      rw [Array.repeat_val, show (255#usize).val = 254 + 1 from rfl, List.replicate_succ]
    rw [hrw, show rootNm.len.val = 1 from rfl, List.take_succ_cons, List.take_zero]
    rfl
  have hrt : r = true := hiff.mpr ⟨[], ⟨by simp, by decide⟩, htake⟩
  rwa [hrt] at hr

theorem sampleLookup_valid : lookup.valid sampleLookup = ok true := by
  have h01 : 0#usize + 1#usize = ok 1#usize := usize_add_eq 0#usize 1#usize 1#usize rfl
  have hsv : lookup.servers_valid_loop sampleLookup.servers 1#usize 0#usize = ok true := by
    unfold lookup.servers_valid_loop
    simp [sampleLookup, Array.index_usize, Slice.index_usize, Endpoint.valid, epSrv,
      table.any, table.any_loop, h01]
    unfold lookup.servers_valid_loop
    simp
  unfold lookup.valid lookup.server_count lookup.servers_valid
  simp only [sampleLookup, rootNm_valid, bind_ok, ↓reduceIte,
    show ((1#u16 = 251#u16) || (1#u16 = 252#u16)) = false by decide,
    show ¬ (1#usize < 1#usize) by decide, show ¬ (1#usize = 0#usize) by decide,
    Bool.false_eq_true]
  exact hsv

theorem noOptMsg_hasOpt : message.Message.has_opt sliceOctets emptyQdMsg = ok false := by
  have h00 : (0#usize : Usize) + 0#usize = ok 0#usize := usize_add_eq 0#usize 0#usize 0#usize rfl
  have hc0 : (UScalar.cast .Usize 0#u16 : Usize) = 0#usize := UScalar.eq_of_val_eq (by scalar_tac)
  unfold message.Message.has_opt message.Message.opt_ttl message.Message.opt_ttl_loop
  simp only [emptyQdMsg, lift, hc0, h00, bind_ok, show ¬ (0#usize < 0#usize) by decide, ↓reduceIte]
  rfl

theorem emptyQdMsg_qc : message.Message.question_count sliceOctets emptyQdMsg = ok 0#u16 := by
  have h41 : 4#usize + 1#usize = ok 5#usize := usize_add_eq 4#usize 1#usize 5#usize rfl
  obtain ⟨hi, hshl, hhiv0, -⟩ := ok_of_wp (UScalar.ShiftLeft_IScalar_spec
    (x := UScalar.cast .U16 (0#u8)) (y := 8#i32) (size := UScalar.size .U16)
    (by decide) (by decide) rfl)
  have hhi0 : hi = 0#u16 := UScalar.eq_of_val_eq (by simpa [UScalar.size] using hhiv0)
  rw [hhi0] at hshl
  have hlen : Slice.len emptyQdSl = 12#usize := UScalar.eq_of_val_eq (by simp [emptyQdSl, emptyQdBytes, Slice.length])
  have hi4 : message.octet emptyQdSl 4#usize = ok 0#u8 := by
    unfold message.octet
    rw [hlen]
    simp only [show (4#usize < 12#usize) by decide, ↓reduceIte, Slice.index_usize,
      emptyQdSl, sl_val, emptyQdBytes, show (4#usize).val = 4 from rfl]
    rfl
  have hi5 : message.octet emptyQdSl 5#usize = ok 0#u8 := by
    unfold message.octet
    rw [hlen]
    simp only [show (5#usize < 12#usize) by decide, ↓reduceIte, Slice.index_usize,
      emptyQdSl, sl_val, emptyQdBytes, show (5#usize).val = 5 from rfl]
    rfl
  unfold message.Message.question_count message.be16
  simp only [sliceOctets, emptyQdMsg, bind_ok, hi4, lift, hshl, h41, hi5]
  rfl

theorem samplePending1_eligible : lookup.eligible samplePending1 0#usize 1#u32 = ok true := by
  have hrem : lookup.removed samplePending1 0#usize = ok false := by
    unfold lookup.removed
    simp only [samplePending1, show ¬ (0#usize >= 64#usize) by decide, ↓reduceIte,
      u64_shr0_eq 0#usize (by decide), bind_ok, lift]
    rfl
  have hsends : lookup.sends samplePending1 0#usize false = ok 0#u32 := by
    unfold lookup.sends
    simp [samplePending1, Array.index_usize, Slice.index_usize, Array.repeat_val]
  unfold lookup.eligible
  simp only [hrem, bind_ok, Bool.false_eq_true, ↓reduceIte,
    show samplePending1.tcp = false from rfl, hsends]
  rfl

theorem samplePending1_in_round : lookup.in_round samplePending1 0#usize = ok false := by
  unfold lookup.in_round lookup.round_place lookup.round_place_loop
  simp [samplePending1]

theorem samplePending1_all_in : lookup.all_in_round samplePending1 1#u32 = ok false := by
  unfold lookup.all_in_round lookup.server_count
  apply bind_step (x := 1#usize)
  · exact ite_step_f (by decide) rfl
  · unfold lookup.all_in_round_loop
    apply ite_step_t (by decide)
    apply bind_step samplePending1_eligible
    apply ite_step_t rfl
    apply bind_step samplePending1_in_round
    exact ite_step_f (by decide) rfl

theorem samplePending1_eligible2 : lookup.eligible samplePending1 0#usize 2#u32 = ok true := by
  have hrem : lookup.removed samplePending1 0#usize = ok false := by
    unfold lookup.removed
    simp only [samplePending1, show ¬ (0#usize >= 64#usize) by decide, ↓reduceIte,
      u64_shr0_eq 0#usize (by decide), bind_ok, lift]
    rfl
  have hsends : lookup.sends samplePending1 0#usize false = ok 0#u32 := by
    unfold lookup.sends
    simp [samplePending1, Array.index_usize, Slice.index_usize, Array.repeat_val]
  unfold lookup.eligible
  simp only [hrem, bind_ok, Bool.false_eq_true, ↓reduceIte,
    show samplePending1.tcp = false from rfl, hsends]
  rfl

theorem samplePending1_is_next2 : lookup.is_next samplePending1 0#usize 2#u32 false = ok true := by
  unfold lookup.is_next
  simp only [samplePending1_eligible2, bind_ok, ↓reduceIte,
    show samplePending1.preferred = none from rfl, Bool.false_eq_true, samplePending1_in_round]
  rfl

theorem samplePending1_is_next : lookup.is_next samplePending1 0#usize 1#u32 false = ok true := by
  unfold lookup.is_next
  simp only [samplePending1_eligible, bind_ok, ↓reduceIte,
    show samplePending1.preferred = none from rfl, Bool.false_eq_true, samplePending1_in_round]
  rfl

theorem samplePending1_first_next : lookup.first_next samplePending1 1#u32 false = ok 0#usize := by
  unfold lookup.first_next lookup.server_count
  apply bind_step (x := 1#usize)
  · exact ite_step_f (by decide) rfl
  · unfold lookup.first_next_loop
    apply ite_step_t (by decide)
    apply bind_step samplePending1_is_next
    exact ite_step_t rfl rfl

theorem samplePending2_eligible (k : Usize) (hk : k.val < 2) :
    lookup.eligible samplePending2Tried0 k 1#u32 = ok true := by
  have hk2 : k = 0#usize ∨ k = 1#usize := by
    rcases (by omega : k.val = 0 ∨ k.val = 1) with h | h
    · exact Or.inl (UScalar.eq_of_val_eq h)
    · exact Or.inr (UScalar.eq_of_val_eq h)
  rcases hk2 with rfl | rfl
  · have hrem : lookup.removed samplePending2Tried0 0#usize = ok false := by
      unfold lookup.removed
      simp only [samplePending2Tried0, show ¬ (0#usize >= 64#usize) by decide, ↓reduceIte,
        u64_shr0_eq 0#usize (by decide), bind_ok, lift]
      rfl
    have hsends : lookup.sends samplePending2Tried0 0#usize false = ok 0#u32 := by
      unfold lookup.sends
      simp [samplePending2Tried0, Array.index_usize, Slice.index_usize, Array.repeat_val]
    unfold lookup.eligible
    simp only [hrem, bind_ok, Bool.false_eq_true, ↓reduceIte,
      show samplePending2Tried0.tcp = false from rfl, hsends]
    rfl
  · have hrem : lookup.removed samplePending2Tried0 1#usize = ok false := by
      unfold lookup.removed
      simp only [samplePending2Tried0, show ¬ (1#usize >= 64#usize) by decide, ↓reduceIte,
        u64_shr0_eq 1#usize (by decide), bind_ok, lift]
      rfl
    have hsends : lookup.sends samplePending2Tried0 1#usize false = ok 0#u32 := by
      unfold lookup.sends
      simp [samplePending2Tried0, Array.index_usize, Slice.index_usize, Array.repeat_val]
    unfold lookup.eligible
    simp only [hrem, bind_ok, Bool.false_eq_true, ↓reduceIte,
      show samplePending2Tried0.tcp = false from rfl, hsends]
    rfl

theorem samplePending2_in_round0 : lookup.in_round samplePending2Tried0 0#usize = ok true := by
  have hc0 : (UScalar.cast .Usize 0#u8 : Usize) = 0#usize := UScalar.eq_of_val_eq (by scalar_tac)
  unfold lookup.in_round lookup.round_place lookup.round_place_loop
  simp only [show samplePending2Tried0.round_count = 1#usize from rfl,
    show (0#usize < 1#usize) by decide, show (0#usize < 2#usize) by decide, ↓reduceIte,
    show samplePending2Tried0.round.index_usize 0#usize = ok 0#u8 from
      array_make2_idx0 0#u8 0#u8 (by decide),
    lift, hc0, bind_ok]
  rfl

theorem samplePending2_in_round1 : lookup.in_round samplePending2Tried0 1#usize = ok false := by
  have h01 : 0#usize + 1#usize = ok 1#usize := usize_add_eq 0#usize 1#usize 1#usize rfl
  have hc0 : (UScalar.cast .Usize 0#u8 : Usize) = 0#usize := UScalar.eq_of_val_eq (by scalar_tac)
  unfold lookup.in_round lookup.round_place
  apply bind_step (x := 1#usize)
  · unfold lookup.round_place_loop
    apply ite_step_t (by decide)
    apply ite_step_t (by decide)
    apply bind_step (array_make2_idx0 0#u8 0#u8 (by decide))
    apply bind_step (x := 0#usize) (by simp only [lift, hc0])
    apply ite_step_f (by decide)
    apply bind_step h01
    unfold lookup.round_place_loop
    exact ite_step_f (by decide) rfl
  · rfl

theorem samplePending2_all_in : lookup.all_in_round samplePending2Tried0 1#u32 = ok false := by
  have h01 : 0#usize + 1#usize = ok 1#usize := usize_add_eq 0#usize 1#usize 1#usize rfl
  unfold lookup.all_in_round lookup.server_count
  apply bind_step (x := 2#usize)
  · exact ite_step_f (by decide) rfl
  · unfold lookup.all_in_round_loop
    apply ite_step_t (by decide)
    apply bind_step (samplePending2_eligible 0#usize (by decide))
    apply ite_step_t rfl
    apply bind_step samplePending2_in_round0
    apply ite_step_t rfl
    apply bind_step h01
    unfold lookup.all_in_round_loop
    apply ite_step_t (by decide)
    apply bind_step (samplePending2_eligible 1#usize (by decide))
    apply ite_step_t rfl
    apply bind_step samplePending2_in_round1
    exact ite_step_f (by decide) rfl

theorem sampleEng_udp_route :
    tick.Dns.udp_route sampleEngWithLookup 0#usize false 42#u16 5300#u16 =
      ok (some (0#usize, .Udp { ep53 with port := 5300#u16 } epSrv)) := by
  have h01 : 0#usize + 1#usize = ok 1#usize := usize_add_eq 0#usize 1#usize 1#usize rfl
  have hc0 : (UScalar.cast .Usize 0#u16 : Usize) = 0#usize := UScalar.eq_of_val_eq (by scalar_tac)
  obtain ⟨bu, hbu, hbu_iff, -⟩ := DnsEngineConfig.usable_port_rfc sampleCfg 5300#u16 (by decide)
  have hbut : bu = true := hbu_iff.mpr ⟨Or.inr (by decide), by decide⟩
  subst hbut
  have hord0 : sampleEngWithLookup.lookups.order.index_usize 0#usize = ok 0#u16 :=
    array_make1_idx0 0#u16 (by decide)
  have hrow0 : sampleEngWithLookup.lookups.rows.index_usize 0#usize = ok samplePending1 :=
    array_make1_idx0 samplePending1 (by decide)
  -- The port test `udp_route` builds: port 5300.
  have hpt : ∀ t : table.PortTaken, t.port = 5300#u16 →
      slots.Slots.any (Pending.Insts.CoreMarkerCopy 1#usize 1#usize)
        (table.PortTaken.Insts.Fictionet_engine_dnsTableTestPending 1#usize 1#usize)
        sampleEngWithLookup.lookups t = ok false := by
    intro t ht
    obtain ⟨port⟩ := t
    simp only at ht
    subst ht
    unfold slots.Slots.any slots.Slots.find
    apply bind_step (x := 1#usize)
    · unfold slots.Slots.find_from_loop
      apply ite_step_t (by decide)
      apply ite_step_t (by decide)
      apply bind_step hord0
      apply bind_step (x := 0#usize) (by simp only [lift, hc0])
      apply ite_step_t (by decide)
      apply bind_step hrow0
      apply bind_step (x := false)
      · unfold table.PortTaken.Insts.Fictionet_engine_dnsTableTestPending
          table.PortTaken.Insts.Fictionet_engine_dnsTableTestPending.test
          table.any table.any_loop
        simp [samplePending1]
      · apply ite_step_f (by decide)
        apply bind_step h01
        unfold slots.Slots.find_from_loop
        exact ite_step_f (by decide) rfl
    · rfl
  have hfr : tick.Dns.fresh sampleEngWithLookup (.Udp { ep53 with port := 5300#u16 } epSrv) 42#u16 = ok true := by
    unfold tick.Dns.fresh
    apply bind_step (x := false)
    · unfold slots.Slots.any slots.Slots.find
      apply bind_step (x := 1#usize)
      · unfold slots.Slots.find_from_loop
        apply ite_step_t (by decide)
        apply ite_step_t (by decide)
        apply bind_step hord0
        apply bind_step (x := 0#usize) (by simp only [lift, hc0])
        apply ite_step_t (by decide)
        apply bind_step hrow0
        apply bind_step (x := false)
        · unfold table.Transmission.Insts.Fictionet_engine_dnsTableTestPending
            table.Transmission.Insts.Fictionet_engine_dnsTableTestPending.test
            table.any table.any_loop
          simp [samplePending1]
        · apply ite_step_f (by decide)
          apply bind_step h01
          unfold slots.Slots.find_from_loop
          exact ite_step_f (by decide) rfl
      · rfl
    · rfl
  have hsrc : tick.Dns.udp_source sampleEngWithLookup 0#usize 0#usize 42#u16 5300#u16 =
      ok (some (.Udp { ep53 with port := 5300#u16 } epSrv)) := by
    unfold tick.Dns.udp_source
    apply ite_step_f (by decide)
    apply bind_step hrow0
    apply bind_step (array_make1_idx0 epSrv (by decide))
    apply bind_step (array_make1_idx0 Address.ZERO (by decide))
    unfold tick.Dns.udp_source_loop
    apply ite_step_t (by decide)
    apply ite_step_t (by decide)
    apply bind_step (array_make1_idx0 ep53 (by decide))
    apply bind_step (x := true) (by
      unfold tick.fits Address.unspecified
      first
        | decide +kernel
        | simp [Address.ZERO, ep53, epSrv, Array.index_usize, Slice.index_usize, lift])
    apply ite_step_t rfl
    apply bind_step hfr
    exact ite_step_t rfl rfl
  unfold tick.Dns.udp_route
  apply bind_step hbu
  apply ite_step_t rfl
  apply bind_step (x := false)
  · exact hpt _ rfl
  apply ite_step_f (by decide)
  apply bind_step hrow0
  apply bind_step (x := 1#usize)
  · unfold lookup.server_count; simp [samplePending1, sampleLookup]
  · unfold tick.Dns.udp_route_loop
    apply ite_step_t (by decide)
    apply bind_step hrow0
    apply bind_step samplePending1_is_next2
    apply bind_step (x := true)
    · unfold lookup.ready
      apply ite_step_f (by decide)
      apply bind_step (x := 0#u64)
      · simp [samplePending1, Array.index_usize, Slice.index_usize, Array.repeat_val]
      · rfl
    apply ite_step_t rfl
    apply bind_step hsrc
    rfl

theorem sampleEng_finish_ok (why : Failure) :
    ∃ s', tick.Dns.finish sampleEngExhausted 0#usize why = ok s' := by
  have hc0 : (UScalar.cast .Usize 0#u16 : Usize) = 0#usize := UScalar.eq_of_val_eq (by scalar_tac)
  have hc064 : (UScalar.cast .U64 0#u32 : U64) = 0#u64 := UScalar.eq_of_val_eq (by scalar_tac)
  have hmul : (2#u64 : U64) * 0#u64 = ok 0#u64 := u64_mul_eq 2#u64 0#u64 0#u64 rfl
  have hadd : (0#u64 : U64) + 1#u64 = ok 1#u64 := u64_add_eq 0#u64 1#u64 1#u64 rfl
  have hsub : (5#u64 : U64) - 1#u64 = ok 4#u64 := u64_sub_eq 5#u64 1#u64 4#u64 (by decide) rfl
  have hsub1 : (1#usize : Usize) - 1#usize = ok 0#usize := usize_sub_eq 1#usize 1#usize 0#usize (by decide) rfl
  have hadd01 : (0#usize : Usize) + 1#usize = ok 1#usize := usize_add_eq 0#usize 1#usize 1#usize rfl
  have hslot0 : slots.Slots.slot (Pending.Insts.CoreMarkerCopy 1#usize 1#usize)
      sampleEngExhausted.lookups 0#usize = ok 0#usize := by
    unfold slots.Slots.slot
    simp only [show (0#usize < sampleEngExhausted.lookups.count) by decide,
      show (0#usize < 1#usize) by decide, ↓reduceIte,
      show sampleEngExhausted.lookups.order.index_usize 0#usize = ok 0#u16 from
        array_make1_idx0 0#u16 (by decide),
      lift, hc0, bind_ok]
  have hrow0 : sampleEngExhausted.lookups.rows.index_usize 0#usize = ok samplePending0Rem :=
    array_make1_idx0 samplePending0Rem (by decide)
  have hdrop : table.drop_where table.QueryOf.Insts.Fictionet_engine_dnsTableTestQueued
      (emptyQueue Queued 1#usize) 1#u64 = ok (emptyQueue Queued 1#usize) := by
    unfold table.drop_where fictionet_core.queue.Queue.impl.len
    simp only [emptyQueue, bind_ok]
    unfold table.drop_where_loop
    exact ite_step_f (by decide) rfl
  have hrem : ∃ s, slots.Slots.remove_at (Pending.Insts.CoreMarkerCopy 1#usize 1#usize)
      sampleEngExhausted.lookups 0#usize = ok s := by
    unfold slots.Slots.remove_at
    rw [show sampleEngExhausted.lookups.count = 1#usize from rfl,
      ite_f (by decide : ¬ (0#usize >= 1#usize)),
      ite_f (by decide : ¬ (1#usize > 1#usize)),
      show sampleEngExhausted.lookups.order.index_usize 0#usize = ok 0#u16 from
        array_make1_idx0 0#u16 (by decide),
      bind_eq, hadd01, bind_eq]
    have hsu : slots.shift_up sampleEngExhausted.lookups.order 1#usize 1#usize =
        ok sampleEngExhausted.lookups.order := by
      unfold slots.shift_up slots.shift_up_loop
      rw [ite_f (by decide : ¬ (1#usize < 1#usize))]
    rw [hsu, bind_eq, hsub1, bind_eq]
    have hupd : ∃ a1, sampleEngExhausted.lookups.order.update 0#usize 0#u16 = ok a1 := by
      unfold Array.update
      exact ⟨_, by simp [sampleEngExhausted, mkDns, Array.make_val]; rfl⟩
    obtain ⟨a1, ha1⟩ := hupd
    exact ⟨_, by rw [ha1, bind_eq]⟩
  obtain ⟨s, hs⟩ := hrem
  obtain ⟨q, hq⟩ := queue_push_empty_ok (T := Queued) (Queued.Failed 1#u64 why)
  refine ⟨{ sampleEngExhausted with client_credits := 4#u64, lookups := s, output := q }, ?_⟩
  unfold tick.Dns.finish Dns.enqueue
  simp only [hslot0, bind_ok, show (0#usize < 1#usize) by decide, ↓reduceIte, hrow0,
    show samplePending0Rem.remaining = 0#u32 from rfl,
    lift, hc064, hmul, hadd, hs, hdrop,
    show sampleEngExhausted.client_credits = 5#u64 from rfl, hsub,
    show samplePending0Rem.request.handle = 1#u64 from rfl,
    show sampleEngExhausted.output = emptyQueue (Queued) 1#usize from rfl, hq]
  rfl

theorem sampleEng_close_idle_ok :
    ∃ s', tick.Dns.close_if_idle sampleEngIdleConn 0#usize = ok (true, s') := by
  have h01 : 0#usize + 1#usize = ok 1#usize := usize_add_eq 0#usize 1#usize 1#usize rfl
  have hsub : (5000#u64 : U64) - 1000#u64 = ok 4000#u64 :=
    u64_sub_eq 5000#u64 1000#u64 4000#u64 (by scalar_tac) (by scalar_tac)
  have hout : wake.Dns.outstanding sampleEngIdleConn 7#u64 = ok (false, sampleEngIdleConn) := by
    have hl : slots.Slots.any (Pending.Insts.CoreMarkerCopy 1#usize 1#usize)
        (table.OnTcp.Insts.Fictionet_engine_dnsTableTestPending 1#usize 1#usize)
        sampleEngIdleConn.lookups 7#u64 = ok false := by
      unfold slots.Slots.any slots.Slots.find slots.Slots.find_from_loop
      simp only [show sampleEngIdleConn.lookups.count = 0#usize from rfl,
        show ¬ (0#usize < 0#usize) by decide, ↓reduceIte, bind_ok]
      rfl
    have hq2 : table.queue_any (table.Uses.Insts.Fictionet_engine_dnsTableTestQueued)
        sampleEngIdleConn.output 7#u64 = ok (false, sampleEngIdleConn.output) := by
      unfold table.queue_any table.queue_any_loop fictionet_core.queue.Queue.impl.len
      simp only [show sampleEngIdleConn.output.len = 0#usize from rfl,
        show ¬ (0#usize > 0#usize) by decide, ↓reduceIte, bind_ok]
    unfold wake.Dns.outstanding
    apply bind_step hl
    apply ite_step_f (by decide)
    apply bind_step hq2
    rfl
  have hrem : ∃ i a, table.remove Connection.Insts.CoreMarkerCopy
      table.KeyIs.Insts.Fictionet_engine_dnsTableTestConnection
      sampleEngIdleConn.connections sampleEngIdleConn.connection_count 7#u64 = ok (i, a) := by
    refine ⟨0#usize, sampleEngIdleConn.connections, ?_⟩
    unfold table.remove table.remove_loop
    apply ite_step_t (by decide)
    apply ite_step_t (by decide)
    apply bind_step (array_make1_idx0 sampleConn (by decide))
    apply bind_step (x := true)
    · unfold table.KeyIs.Insts.Fictionet_engine_dnsTableTestConnection
        table.KeyIs.Insts.Fictionet_engine_dnsTableTestConnection.test
      simp only [sampleConn]; rfl
    · apply ite_step_t rfl
      apply bind_step h01
      unfold table.remove_loop
      exact ite_step_f (by decide) rfl
  obtain ⟨i1, a1, hrem_eq⟩ := hrem
  obtain ⟨q, hq⟩ := queue_push_empty_ok (T := Queued) (Queued.Close 7#u64)
  refine ⟨{ sampleEngIdleConn with connection_count := i1, connections := a1, output := q }, ?_⟩
  unfold tick.Dns.close_if_idle
  apply ite_step_f (by decide)
  apply bind_step (array_make1_idx0 sampleConn (by decide))
  apply bind_step (x := 1000#u64)
  · unfold wake.Dns.idle_ms; rfl
  · apply ite_step_f (by change ¬ (1000#u64 > 5000#u64); scalar_tac)
    apply bind_step hsub
    apply ite_step_f (by change ¬ (0#u64 > 4000#u64); scalar_tac)
    apply bind_step hout
    apply ite_step_f (by decide)
    apply bind_step (x := true)
    · unfold Dns.room fictionet_core.queue.Queue.impl.len
      simp only [show sampleEngIdleConn.output.len = 0#usize from rfl, bind_ok]
      rw [usize_sub_eq 1#usize 0#usize 1#usize (by decide) rfl, bind_ok]
      rfl
    apply ite_step_t rfl
    apply bind_step hrem_eq
    apply bind_step (x := { sampleEngIdleConn with connection_count := i1, connections := a1, output := q })
    · unfold Dns.enqueue
      apply bind_step hq
      rfl
    · rfl

theorem emptyQueue_holds (T : Type) :
    QueueProofs.Holds (emptyQueue T 1#usize) [] := by
  refine ⟨rfl, by simp, ⟨fun _ => by simp [emptyQueue], fun k _ hk => ?_⟩, fun k hk => by simp at hk⟩
  have hk0 : k = 0 := by
    have h1 : (1#usize).val = 1 := rfl
    simp [emptyQueue, h1] at hk; omega
  subst hk0
  simp [emptyQueue, QueueProofs.pos, Array.repeat_val]

theorem exLowerNm_take :
    (exLowerNm.wire.val.take exLowerNm.len.val).map (fun b : Std.U8 => UInt8.ofBitVec b.bv) =
      Dns.Name.flat exLowerN := by
  have hrw : exLowerNm.wire.val = exLowerList ++ List.replicate 251 0#u8 := by
    simp only [exLowerNm, Array.make_val]
  rw [hrw, show exLowerNm.len.val = 4 from rfl,
    List.take_append_of_le_length (by simp [exLowerList])]
  decide

theorem sampleEngWithLookup_clear0 :
    tick.Dns.clear_queries sampleEngWithLookup 0#usize = ok sampleEngWithLookup := by
  unfold tick.Dns.clear_queries
  have hrow0 : sampleEngWithLookup.lookups.rows.index_usize 0#usize = ok samplePending1 :=
    array_make1_idx0 samplePending1 (by decide)
  simp only [hrow0, bind_ok,
    show (samplePending1.attempt_count != 0#usize) = false by decide,
    Bool.false_eq_true, ↓reduceIte]

/-- A responder with every arena a slice: no zones, a stage of 512 octets and
two section rows, offering 512 octets over UDP. -/
def sliceServer : responder.Server Unit (Slice responder.ZoneRow) (Slice responder.RecordRow)
    (Slice responder.BlockedRow) (Slice U8) (Slice U8) (Slice fictionet_proto_dns.dns_message.Record) :=
  { zones_len := 0#usize, records_len := 0#usize, blocked_len := 0#usize, octets_len := 0#usize,
    config := ⟨512#u16⟩
    arenas := { zones := sl [], records := sl [], blocked := sl [], octets := sl []
                stage := sl (List.replicate 512 0#u8) (by rw [List.length_replicate]; scalar_tac)
                sections := sl [responder.write.EMPTY, responder.write.EMPTY] (by simp; scalar_tac) }
    scratch := emptyScratch }

theorem sliceServer_stage_len : sliceServer.arenas.stage.val.length = 512 := by
  show (sl (List.replicate 512 0#u8) _).val.length = 512
  rw [sl_val, List.length_replicate]

theorem sliceServer_sections_len : sliceServer.arenas.sections.val.length = 2 := by
  show (sl [responder.write.EMPTY, responder.write.EMPTY] _).val.length = 2
  rw [sl_val]; rfl

theorem sliceServer_stage : ∃ s, DnsResponderArena.sliceRef.as_ref sliceServer.arenas.stage = ok s ∧
    1 ≤ s.length ∧ s.length + 65600 ≤ Usize.max := by
  refine ⟨sliceServer.arenas.stage, rfl, ?_, ?_⟩
  · show 1 ≤ sliceServer.arenas.stage.val.length
    rw [sliceServer_stage_len]; omega
  · show sliceServer.arenas.stage.val.length + 65600 ≤ Usize.max
    rw [sliceServer_stage_len]; scalar_tac

theorem sliceServer_sections : ∃ s, DnsResponderArena.sliceRef.as_ref sliceServer.arenas.sections =
    ok s ∧ 1 ≤ s.length := by
  refine ⟨sliceServer.arenas.sections, rfl, ?_⟩
  show 1 ≤ sliceServer.arenas.sections.val.length
  rw [sliceServer_sections_len]; omega

theorem multiQdSl_max : multiQdSl.val.length + 65600 ≤ Usize.max := by
  rw [show multiQdSl.val = multiQdBytes from sl_val _ _]; simp [multiQdBytes]; scalar_tac

theorem multiQdMsg_qr : multiQdMsg.header.qr = false := by decide +kernel

theorem multiQdMsg_overflow : Dns.StandardQuestionOverflow multiQdMsg := by
  unfold Dns.StandardQuestionOverflow
  decide +kernel


end DnsEngineAcceptance
