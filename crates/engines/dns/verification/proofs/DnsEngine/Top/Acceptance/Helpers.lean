import DnsEngine.Top.Acceptance.Fixtures
import DnsEngine.Effect.DnsMessage.ScratchNew
import DnsEngine.Record.Responder.Arena
import DnsEngine.Effect.Config.TablesValid
import DnsEngine.Effect.Dns.Enqueue
import DnsEngine.Effect.Address.IsOf
import DnsEngine.Effect.Address.Zero
import DnsEngine.Effect.Address.Unspecified
import DnsEngine.Effect.Constants.ClockLimit
import DnsEngine.Effect.Constants.HighPorts
import DnsEngine.Effect.Dns.New
import DnsEngine.Effect.Dns.Room
import DnsEngine.Effect.Endpoint.Same
import DnsEngine.Effect.Endpoint.Valid
import DnsEngine.Effect.Route.IsTcp
import DnsEngine.Effect.Route.Same
import DnsEngine.Effect.Lookup.AllInRound
import DnsEngine.Effect.Lookup.Eligible
import DnsEngine.Effect.Lookup.Empty
import DnsEngine.Effect.Lookup.FirstNext
import DnsEngine.Effect.Lookup.IsNext
import DnsEngine.Effect.Lookup.Ready
import DnsEngine.Effect.Lookup.ServerCount
import DnsEngine.Effect.Lookup.Valid
import DnsEngine.Effect.Message.Be16
import DnsEngine.Effect.Message.HasOpt
import DnsEngine.Effect.Message.QuestionCount
import DnsEngine.Effect.Queue.Len
import DnsEngine.Effect.Queue.New
import DnsEngine.Effect.Slots.Any
import DnsEngine.Effect.Slots.New
import DnsEngine.Effect.Slots.RemoveAt
import DnsEngine.Effect.Slots.Slot
import DnsEngine.Effect.Table.DropWhere
import DnsEngine.Effect.Table.QueueAny
import DnsEngine.Effect.Table.Remove
import DnsEngine.Effect.Table.KeyIs
import DnsEngine.Effect.Table.OnTcp
import DnsEngine.Effect.Table.PortTaken
import DnsEngine.Effect.Table.TransmissionPending
import DnsEngine.Effect.Tick.ClearQueries
import DnsEngine.Effect.Tick.CloseIfIdle
import DnsEngine.Effect.Tick.Finish
import DnsEngine.Effect.Tick.Fits
import DnsEngine.Effect.Tick.Fresh
import DnsEngine.Effect.Tick.UdpRoute
import DnsEngine.Effect.Tick.UdpSource
import DnsEngine.Effect.Wake.Awaited
import DnsEngine.Effect.Wake.IdleMs
import DnsEngine.Effect.Wake.Outstanding
import DnsEngine.Effect.Queue.Push

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsEngineAcceptance


/-! ## Helper lemmas for witnesses and refutations -/



/-- A scratch table with no chains: the one `Scratch::new` makes. -/
def emptyScratch : fictionet_proto_dns.dns_message.Scratch := DnsEffect.DnsMessage.scratchNew

def rootNameBytes : Array U8 255#usize := Array.repeat 255#usize 0#u8

/-- The question for the root, A, IN. -/
def rootQuestion : Question :=
  DnsBuild.question { names.Name.ROOT with len := 1#u8, wire := rootNameBytes } (qtype := 1#u16)
    (qclass := 1#u16)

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

def multiQdMsg : Dns.Message where
  header := Dns.decodeHeader (multiQdBytes.map (fun b : U8 => UInt8.ofBitVec b.bv))
  question := [sampleDnsQ1, sampleDnsQ1]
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

theorem usize_add_eq (a b c : Usize) (h : a.val + b.val = c.val) :
    a + b = ok c := by
  obtain ⟨z, hz, hzv⟩ := ok_of_wp (UScalar.add_spec (x := a) (y := b) (by scalar_tac))
  have : z = c := UScalar.eq_of_val_eq (by omega)
  rwa [this] at hz

theorem u64_sub_eq (a b c : U64) (h : b.val ≤ a.val) (hc : a.val - b.val = c.val) :
    a - b = ok c := by
  obtain ⟨z, hz, hzv⟩ := ok_of_wp (UScalar.sub_spec (x := a) (y := b) (by scalar_tac))
  have : z = c := UScalar.eq_of_val_eq (by omega)
  rwa [this] at hz

theorem array_make1_idx0 {T : Type} (x : T) (h : [x].length = (1#usize).val) :
    (Array.make 1#usize [x] h).index_usize 0#usize = ok x := by
  simp [Array.index_usize, Array.make_val]

theorem ep_same_self (e : Endpoint) : Endpoint.same e e = ok true := by
  rw [DnsEffect.Lib.endpoint_same_eq, DnsEffect.Lib.endpointSame_self]

theorem udp_route_same_self (l r : Endpoint) :
    Route.same (.Udp l r) (.Udp l r) = ok true := by
  rw [DnsEffect.Lib.route_same_eq, DnsEffect.Lib.routeSame_self]

theorem exLowerN_valid : Dns.Name.Valid exLowerN :=
  ⟨by simp [exLowerN, Dns.Label.Valid], by decide⟩

theorem exUpperN_valid : Dns.Name.Valid exUpperN :=
  ⟨by simp [exUpperN, Dns.Label.Valid], by decide⟩

theorem wwwExN_valid : Dns.Name.Valid wwwExN :=
  ⟨by simp [wwwExN, Dns.Label.Valid], by decide⟩

theorem emptyQueue_holds (T : Type) :
    QueueProofs.Holds (DnsBuild.queue T 1#usize) [] := by
  refine ⟨rfl, by simp, ⟨fun _ => by simp [DnsBuild.queue], fun k _ hk => ?_⟩, fun k hk => by simp at hk⟩
  have hk0 : k = 0 := by
    have h1 : (1#usize).val = 1 := rfl
    simp [h1] at hk; omega
  subst hk0
  simp [DnsBuild.queue, QueueProofs.pos, Array.repeat_val]

theorem slots_new_ok {T : Type} (N : Usize) (inst : core.marker.Copy T) (empty : T) :
    ∃ s, slots.Slots.new N inst empty = ok s := by
  obtain ⟨s, hs, -⟩ := DnsEffect.Slots.new_spec N inst empty
  exact ⟨s, hs⟩

theorem queue_push_empty_ok {T : Type} (item : T) :
    ∃ q, fictionet_core.queue.Queue.push (DnsBuild.queue T 1#usize) item =
      ok (core.result.Result.Ok (), q) := by
  obtain ⟨po⟩ := DnsEffect.Queue.push_named (DnsBuild.queue T 1#usize) [] (emptyQueue_holds T) item
  match po with
  | { r := r, q' := q', run := hpush, pushed := hcase } =>
  cases hcase with
  | stored _ hr _ => subst hr; exact ⟨q', hpush⟩
  | full hle _ _ => exfalso; simp at hle

theorem sampleCfg_tables_valid : Config.tables_valid sampleCfg = ok true := by
  rw [DnsEffect.Config.tables_valid_eq sampleCfg DnsEffect.Lib.addressIsOf
    (fun e _ a _ => DnsEffect.Lib.address_is_of_eq a e), ok.injEq]
  decide

theorem sampleCfg_new_exists :
    ∃ eng : Dns 1#usize 1#usize 1#usize 1#usize 1#usize 1#usize 1#usize,
      Dns.new 1#usize 1#usize 1#usize 1#usize 1#usize sampleCfg = ok (some eng) := by
  obtain ⟨p, hp, -⟩ := DnsEffect.Lookup.empty_spec (S := 1#usize) (A := 1#usize)
  obtain ⟨sl, hsl, -⟩ := DnsEffect.Slots.new_spec 1#usize (Pending.Insts.CoreMarkerCopy 1#usize 1#usize) p
  obtain ⟨sr, hsr, -⟩ := DnsEffect.Slots.new_spec 1024#usize Rtt.Insts.CoreMarkerCopy Rtt.ZERO
  have hq : fictionet_core.queue.Queue.new Queued 1#usize = ok (DnsBuild.queue Queued 1#usize) :=
    (DnsEffect.Queue.new_effect Queued 1#usize _).mpr
      ⟨by simp [DnsBuild.queue, Array.repeat_val], rfl, rfl⟩
  have checks : DnsEffect.Lib.DnsNewChecks 1#usize 1#usize 1#usize 1#usize 1#usize sampleCfg := by
    constructor <;>
      simp (config := { failIfUnchanged := false }) only
        [DnsEffect.Lib.high_ports_val, DnsEffect.Lib.clock_limit_val] <;> decide
  exact ⟨_, (DnsEffect.Lib.dns_new_effect sampleCfg _).mpr
    (.built (s := { mkDns sampleCfg sl (Array.repeat 1#usize Connection.ZERO) 0#usize
        (DnsBuild.queue Queued 1#usize) 0#u64 0#u64 with rtts := sr })
      checks sampleCfg_tables_valid hq hp hsl hsr (by constructor <;> simp [mkDns]))⟩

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
  rw [DnsEffect.Lookup.valid_eq sampleLookup true rootNm_valid DnsEffect.Lib.endpointValid
    DnsEffect.Lib.endpointSame (fun e _ => DnsEffect.Lib.endpoint_valid_eq e)
    (fun a _ b _ => DnsEffect.Lib.endpoint_same_eq a b), ok.injEq]
  decide

theorem noOptMsg_hasOpt : message.Message.has_opt sliceOctets emptyQdMsg = ok false := by
  rw [DnsEffect.Message.has_opt_eq, ok.injEq]
  decide

theorem emptyQdMsg_qc : message.Message.question_count sliceOctets emptyQdMsg = ok 0#u16 :=
  (DnsEffect.Message.question_count_effect sliceOctets emptyQdMsg 0#u16).mpr
    ⟨emptyQdSl, rfl, (DnsEffect.Message.be16_effect emptyQdSl 4#usize 0#u16).mpr
      ⟨by scalar_tac, by rw [emptyQdSl, sl_val]; decide⟩⟩

theorem samplePending1_all_in : lookup.all_in_round samplePending1 1#u32 = ok false := by
  rw [DnsEffect.Lookup.all_in_round_eq, ok.injEq]
  decide

theorem samplePending1_is_next2 : lookup.is_next samplePending1 0#usize 2#u32 false = ok true := by
  rw [DnsEffect.Lookup.is_next_eq, ok.injEq]
  decide

theorem samplePending1_first_next : lookup.first_next samplePending1 1#u32 false = ok 0#usize :=
  (DnsEffect.Lookup.first_next_effect samplePending1 1#u32 false 0#usize).mpr (by decide)

theorem samplePending2_eligible (k : Usize) (hk : k.val < 2) :
    lookup.eligible samplePending2Tried0 k 1#u32 = ok true := by
  rw [DnsEffect.Lookup.eligible_eq]
  rcases (by omega : k.val = 0 ∨ k.val = 1) with h | h <;> rw [h, ok.injEq] <;> decide

theorem samplePending2_all_in : lookup.all_in_round samplePending2Tried0 1#u32 = ok false := by
  rw [DnsEffect.Lookup.all_in_round_eq, ok.injEq]
  decide

theorem sampleEng_udp_route :
    tick.Dns.udp_route sampleEngWithLookup 0#usize false 42#u16 5300#u16 =
      ok (some (0#usize, .Udp { ep53 with port := 5300#u16 } epSrv)) := by
  obtain ⟨bu, hbu, hbu_iff, -⟩ := DnsEngineConfig.usable_port_rfc sampleCfg 5300#u16 (by decide)
  have hbut : bu = true := hbu_iff.mpr ⟨Or.inr (by decide), by decide⟩
  subst hbut
  have hrow0 : sampleEngWithLookup.lookups.rows.index_usize 0#usize = ok samplePending1 :=
    array_make1_idx0 samplePending1 (by decide)
  -- No lookup holds the port: the one lookup has no transmission.
  have hfree : ∀ key : table.PortTaken, key.port = 5300#u16 →
      slots.Slots.any (Pending.Insts.CoreMarkerCopy 1#usize 1#usize)
        (table.PortTaken.Insts.Fictionet_engine_dnsTableTestPending 1#usize 1#usize)
        sampleEngWithLookup.lookups key = ok false := by
    intro key _
    rw [DnsEffect.Slots.any_eq _ _ _ _ (fun _ => false) (fun x hx => by
      rw [show x = samplePending1 by simpa [sampleEngWithLookup, mkDns, Array.make_val] using hx]
      exact DnsEffect.Table.portTaken_test key samplePending1), ok.injEq]
    decide
  -- The route is fresh: the one lookup has no transmission.
  have hfresh : tick.Dns.fresh sampleEngWithLookup (.Udp { ep53 with port := 5300#u16 } epSrv)
      42#u16 = ok true := by
    refine DnsEffect.Tick.fresh_of_any (found := false) (fun t _ _ => ?_)
    rw [DnsEffect.Slots.any_eq _ _ _ _ (fun _ => false) (fun x hx => by
      rw [show x = samplePending1 by simpa [sampleEngWithLookup, mkDns, Array.make_val] using hx]
      exact DnsEffect.Table.transmission_pending_test t samplePending1 (fun _ => false)
        (fun a ha => by simp [DnsEffect.Table.live, samplePending1] at ha)), ok.injEq]
    decide
  have hfit : tick.fits ep53 epSrv Address.ZERO = ok true :=
    (DnsEffect.Tick.fits_effect ep53 epSrv Address.ZERO true).mpr
      (.any rfl (by rw [DnsEffect.Lib.address_unspecified_eq, DnsEffect.Lib.addressUnspecified_zero]))
  have hsrc : tick.Dns.udp_source sampleEngWithLookup 0#usize 0#usize 42#u16 5300#u16 =
      ok (some (.Udp { ep53 with port := 5300#u16 } epSrv)) :=
    (DnsEffect.Tick.udp_source_effect _ _ _ _ _ _).mpr
      (.found (i := 0#usize) (by decide) hrow0 (array_make1_idx0 epSrv (by decide))
        (array_make1_idx0 Address.ZERO (by simp)) (by decide)
        (array_make1_idx0 ep53 (by decide)) hfit hfresh
        (fun j hj => absurd hj (Nat.not_lt_zero _)))
  have hready : lookup.ready samplePending1 0#usize sampleEngWithLookup.now = ok true := by
    rw [DnsEffect.Lookup.ready_eq, ok.injEq]
    decide
  exact DnsEffect.Tick.udp_route_found hbu hfree hrow0 (DnsEffect.Lookup.server_count_eq _)
    (by decide) samplePending1_is_next2 hready hsrc (fun j hj => absurd hj (Nat.not_lt_zero _))

theorem sampleEng_finish_ok (why : Failure) :
    ∃ s', tick.Dns.finish sampleEngExhausted 0#usize why = ok s' := by
  have hslot : slots.Slots.slot (Pending.Insts.CoreMarkerCopy 1#usize 1#usize)
      sampleEngExhausted.lookups 0#usize = ok 0#usize := by
    rw [DnsEffect.Slots.slot_eq, ok.injEq]
    apply UScalar.eq_of_val_eq
    rw [DnsEffect.Slots.slotAt_val _ _ (by decide)]
    simp [sampleEngExhausted, mkDns, Array.make_val]
  have hrow0 : sampleEngExhausted.lookups.rows.index_usize 0#usize = ok samplePending0Rem :=
    array_make1_idx0 samplePending0Rem (by decide)
  obtain ⟨lookups, hrem⟩ := DnsEffect.Slots.remove_at_ok
    (Pending.Insts.CoreMarkerCopy 1#usize 1#usize) sampleEngExhausted.lookups 0#usize
  have hnone : ∀ x ∈ ([] : List Queued), table.QueryOf.Insts.Fictionet_engine_dnsTableTestQueued.test
      samplePending0Rem.request.handle x = ok ((fun _ => false) x) :=
    fun _ h => absurd h List.not_mem_nil
  obtain ⟨q, walk⟩ := DnsEffect.Table.DropWalk.total
    table.QueryOf.Insts.Fictionet_engine_dnsTableTestQueued samplePending0Rem.request.handle
    (emptyQueue_holds Queued) hnone
  have hdrop := (DnsEffect.Table.drop_where_effect _ sampleEngExhausted.output _ q).mpr walk
  have hq := walk.holds (emptyQueue_holds Queued) hnone
  obtain ⟨q1, henq, -⟩ := DnsEffect.Dns.enqueue_room
    { sampleEngExhausted with client_credits := 4#u64, output := q, lookups := lookups }
    (Queued.Failed samplePending0Rem.request.handle why) [] hq (by decide)
  exact ⟨_, (DnsEffect.Tick.finish_effect _ _ _ _).mpr
    (.failed (credits := 1#u64) hslot (by decide) hrow0 (by decide) hrem
      (u64_sub_eq 5#u64 1#u64 4#u64 (by decide) rfl) hdrop henq)⟩

theorem sampleEng_close_idle_ok :
    ∃ s', tick.Dns.close_if_idle sampleEngIdleConn 0#usize = ok (true, s') := by
  -- No lookup is on connection 7: the lookup table is empty.
  have hl : slots.Slots.any (Pending.Insts.CoreMarkerCopy 1#usize 1#usize)
      (table.OnTcp.Insts.Fictionet_engine_dnsTableTestPending 1#usize 1#usize)
      sampleEngIdleConn.lookups 7#u64 = ok false := by
    rw [DnsEffect.Slots.any_eq _ _ _ _
      (fun row => (DnsEffect.Table.live row.attempts row.attempt_count).any
        (fun a => DnsEffect.Lib.routeIsTcp a.route 7#u64))
      (fun x _ => DnsEffect.Table.onTcp_pending_test 7#u64 x _
        (fun a _ => DnsEffect.Lib.route_is_tcp_eq a.route 7#u64)), ok.injEq]
    decide
  -- Nothing is queued.
  have hnone : ∀ x ∈ ([] : List Queued),
      table.Uses.Insts.Fictionet_engine_dnsTableTestQueued.test 7#u64 x = ok ((fun _ => false) x) :=
    fun _ h => absurd h List.not_mem_nil
  obtain ⟨⟨b, q⟩, walk⟩ := DnsEffect.Table.AnyWalk.total
    table.Uses.Insts.Fictionet_engine_dnsTableTestQueued 7#u64
    (emptyQueue_holds Queued) hnone
  have hb : b = false := walk.found (emptyQueue_holds Queued) hnone
  subst hb
  have hscan := (DnsEffect.Table.queue_any_effect _ sampleEngIdleConn.output _ _).mpr walk
  have hq := walk.holds (emptyQueue_holds Queued) hnone
  have hout : wake.Dns.outstanding sampleEngIdleConn 7#u64 =
      ok (false, { sampleEngIdleConn with output := q }) :=
    (DnsEffect.Wake.outstanding_effect _ _ _).mpr (.queued hl hscan)
  have hlen : q.len.val = 0 := DnsEffect.Queue.len_val q [] hq
  have hroom : Dns.room { sampleEngIdleConn with output := q } = ok true :=
    (DnsEffect.Lib.room_effect _ _).mpr
      ⟨by simp only [hlen]; decide, by simp only [DnsEffect.Lib.roomFor, hlen]; decide⟩
  have hremove := DnsEffect.Table.remove_eq Connection.Insts.CoreMarkerCopy
    table.KeyIs.Insts.Fictionet_engine_dnsTableTestConnection sampleEngIdleConn.connections
    sampleEngIdleConn.connection_count (7#u64 : table.KeyIs) (fun row => decide (row.key = 7#u64))
    (fun x _ => DnsEffect.Table.keyIs_test 7#u64 x)
  obtain ⟨q1, henq, -⟩ := DnsEffect.Dns.enqueue_room
    { sampleEngIdleConn with
      output := q
      connection_count := DnsEffect.Table.keptCount sampleEngIdleConn.connections
        sampleEngIdleConn.connection_count (fun row => decide (row.key = 7#u64))
      connections := DnsEffect.Table.removed sampleEngIdleConn.connections
        sampleEngIdleConn.connection_count (fun row => decide (row.key = 7#u64)) }
    (Queued.Close 7#u64) [] hq (by decide)
  exact ⟨_, (DnsEffect.Tick.close_if_idle_effect _ _ _ _).mpr
    (.closed (by decide) (array_make1_idx0 sampleConn (by decide))
      (DnsEffect.Wake.idle_ms_eq _ _) (by decide)
      (u64_sub_eq 5000#u64 1000#u64 4000#u64 (by scalar_tac) (by scalar_tac)) (by decide)
      (DnsEffect.Wake.awaited_served _ _ rfl) hout hroom hremove henq)⟩

theorem exLowerNm_take :
    (exLowerNm.wire.val.take exLowerNm.len.val).map (fun b : Std.U8 => UInt8.ofBitVec b.bv) =
      Dns.Name.flat exLowerN := by
  have hrw : exLowerNm.wire.val = exLowerList ++ List.replicate 251 0#u8 := by
    simp only [exLowerNm, Array.make_val]
  rw [hrw, show exLowerNm.len.val = 4 from rfl,
    List.take_append_of_le_length (by simp [exLowerList])]
  decide

theorem sampleEngWithLookup_clear0 :
    tick.Dns.clear_queries sampleEngWithLookup 0#usize = ok sampleEngWithLookup :=
  (DnsEffect.Tick.clear_queries_effect _ _ _).mpr
    (.none (array_make1_idx0 samplePending1 (by decide)) rfl)

/-- A responder with every arena a slice: no zones, a stage of 512 octets and
two section rows, offering 512 octets over UDP. -/
noncomputable def sliceServer : responder.Server Unit (Slice responder.ZoneRow) (Slice responder.RecordRow)
    (Slice responder.BlockedRow) (Slice U8) (Slice U8) (Slice fictionet_proto_dns.dns_message.Record) :=
  DnsBuild.server
    (DnsBuild.arenas (sl []) (sl []) (sl []) (sl [])
      (sl (List.replicate 512 0#u8) (by rw [List.length_replicate]; scalar_tac))
      (sl [responder.write.EMPTY, responder.write.EMPTY] (by simp; scalar_tac)))
    emptyScratch

theorem sliceServer_stage_len : sliceServer.arenas.stage.val.length = 512 := by
  show (sl (List.replicate 512 0#u8) _).val.length = 512
  rw [sl_val, List.length_replicate]

theorem sliceServer_sections_len : sliceServer.arenas.sections.val.length = 2 := by
  show (sl [responder.write.EMPTY, responder.write.EMPTY] _).val.length = 2
  rw [sl_val]; simp

theorem sliceServer_stage : ∃ s, DnsBuild.sliceRef.as_ref sliceServer.arenas.stage = ok s ∧
    1 ≤ s.length ∧ s.length + 65600 ≤ Usize.max := by
  refine ⟨sliceServer.arenas.stage, rfl, ?_, ?_⟩
  · show 1 ≤ sliceServer.arenas.stage.val.length
    rw [sliceServer_stage_len]; omega
  · show sliceServer.arenas.stage.val.length + 65600 ≤ Usize.max
    rw [sliceServer_stage_len]; scalar_tac

theorem sliceServer_sections : ∃ s, DnsBuild.sliceRef.as_ref sliceServer.arenas.sections =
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
