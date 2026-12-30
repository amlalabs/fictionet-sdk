import DhcpEngine.Top.Server.Top
import DhcpServerProofs

/-! # The server's SHOULDs over its runs

`server_meets_shoulds`: in every run of the translated server
(`crates/engines/dhcp/src/server.rs`) from `Server::new`, on every configuration
the constructor accepts and every lawful memory (`MeetsShoulds`):

* every `tick` that reports `true` lets go of each offer whose hold has
  ended (RFC 2131 section 3.1 step 2, section 4.3.2;
  `Dhcp.OfferReclaimShould`). An address times out when every offer row
  held for it before the call is held until a moment at or before the clock
  after the call (`Server::tick` drops the rows with
  `held_until_ms <= now`, `table::drop_offers`);
* every reply keeps the order of the address lists (RFC 2132 sections 3.5
  to 3.13 and 8: "listed in order of preference";
  `Dhcp.PreferenceOrderShould`) and of the static routes (RFC 2132 section
  5.8: "listed in descending order of priority";
  `Dhcp.StaticRouteOrderShould`) of the values the RFC 2131 section 4.3.1
  rules select for the client (`Dhcp.ServerConfig.SelectOk`, which names
  one value per code: the administrator's configured value, or the
  existing binding's).

The order a server cannot know otherwise is the administrator's: a
configured address list or route list is the administrator's order of
preference, and the server sends a selected value unchanged
(`ServerParamsMust`). The orders are read from that selection
(`preferenceOf`, `routesOf`); `select_unique` shows the selection is the
only one `SelectOk` allows. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpServerView DhcpServerInv DhcpServerRun
open DhcpAddress (num)

namespace DhcpServerShould

variable {M B O D Pl J : Type}

/-! ## The orders of the selected values -/

/-- The typed value of the selected value of code `c` (as
`Dhcp.Message.value` reads an option). -/
def valueOf (want : UInt8 → Option Dhcp.Bytes) (c : UInt8) : Option Dhcp.Value :=
  match want c, Dhcp.kindOf c with
  | some v, some k => k.decode v
  | _, _ => none

/-- The administrator's order of preference of the addresses of option `c`:
the address list of the value selected for it. -/
def preferenceOf (want : UInt8 → Option Dhcp.Bytes) (c : UInt8) : List Dhcp.IPv4 :=
  match valueOf want c with
  | some (.addrs l) => l
  | _ => []

/-- The administrator's order of priority of the static routes: the route
list of the value selected for option 33. -/
def routesOf (want : UInt8 → Option Dhcp.Bytes) : List (Dhcp.IPv4 × Dhcp.IPv4) :=
  match valueOf want 33 with
  | some (.addrPairs l) => l
  | _ => []

/-- The binding the RFC 2131 section 4.3.1 rules read for reply `x`
(`Dhcp.ServerReplyOk`: none for a DHCPINFORM). -/
def bindingFor (cfg : Dhcp.ServerConfig) (rx : Dhcp.IPv4) (db : Dhcp.ServerDb)
    (req : Dhcp.Message) (x : Dhcp.ServerSend × Dhcp.Message × Dhcp.Bytes × Dhcp.Dest) :
    Option Dhcp.Binding :=
  match x.1 with
  | .ackInform _ => none
  | _ => db.binding (cfg.key req rx)

/-- Reply `x` to `req` keeps the orders of the values selected for the
client. -/
def OrderOk (cfg : Dhcp.ServerConfig) (rx : Dhcp.IPv4) (db : Dhcp.ServerDb) (req : Dhcp.Message)
    (x : Dhcp.ServerSend × Dhcp.Message × Dhcp.Bytes × Dhcp.Dest) : Prop :=
  ∃ want, cfg.SelectOk (bindingFor cfg rx db req x) (Dhcp.netOf req rx) req want ∧
    Dhcp.PreferenceOrderShould (preferenceOf want) x.2.1 ∧
    Dhcp.StaticRouteOrderShould (routesOf want) x.2.1

/-- `SelectOk` names one value per code: the selection is unique. -/
theorem select_unique {cfg : Dhcp.ServerConfig} {b : Option Dhcp.Binding} {net : Dhcp.IPv4}
    {req : Dhcp.Message} {w w' : UInt8 → Option Dhcp.Bytes} (h : cfg.SelectOk b net req w)
    (h' : cfg.SelectOk b net req w') : w = w' := by
  funext c
  have h1 := h c
  have h2 := h' c
  unfold Dhcp.ServerConfig.choices at h1 h2
  split at h1 <;> simp_all

/-- The address-list codes and code 33 are configuration codes, none of them
a lease timer, and a DHCPNAK MUST NOT carry them. -/
theorem listed_code {c : UInt8} (hc : c ∈ Dhcp.preferenceListed ∨ c = 33) :
    Dhcp.isConfigParam c = true ∧ c ≠ 58 ∧ c ≠ 59 ∧
      ∀ r, Dhcp.serverOptionRule (.nak r) c = .mustNot := by
  simp only [Dhcp.preferenceListed, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | rfl <;>
    exact ⟨by decide, by decide, by decide, fun r => by simp [Dhcp.serverOptionRule]⟩

/-- A reply that meets the message and parameter MUSTs carries, for a
configuration code other than the timers that a DHCPNAK may not carry,
exactly the selected value when it carries one (`ServerParamsMust` clauses 1
and 2, `ServerSendMust`). -/
theorem opts_selected {self : Dhcp.IPv4 → Prop} {want : UInt8 → Option Dhcp.Bytes}
    {s : Dhcp.ServerSend} {m : Dhcp.Message} (hp : Dhcp.ServerParamsMust self want s m)
    (hs : Dhcp.ServerSendMust self s m) {c : UInt8} (hcfg : Dhcp.isConfigParam c = true)
    (h58 : c ≠ 58) (h59 : c ≠ 59) (hnak : ∀ r, Dhcp.serverOptionRule (.nak r) c = .mustNot)
    {v : Dhcp.Bytes} (hv : m.opts c = some v) : want c = some v := by
  cases s with
  | nak r =>
    have hrule := hs.option_rules c
    rw [hnak r] at hrule
    simp [Dhcp.Req.mustHold, Dhcp.Message.has, hv] at hrule
  | offer r | ackRequest r | ackInform r =>
    obtain ⟨h1, h2, -⟩ := hp
    cases hw : want c with
    | none =>
      have := h1 c hcfg hw (Or.inl (by simp [h58, h59]))
      simp [Dhcp.Message.has, hv] at this
    | some v' =>
      rcases h2 c v' hcfg hw with h | h <;> rw [hv] at h <;> simp_all

/-- A typed option value of a reply carrying the selected value is the
selected value's. -/
theorem value_selected {want : UInt8 → Option Dhcp.Bytes} {m : Dhcp.Message} {c : UInt8}
    (h : ∀ v, m.opts c = some v → want c = some v) : ∀ x, m.value c = some x → valueOf want c = some x := by
  intro x hx
  unfold Dhcp.Message.value at hx
  unfold valueOf
  cases ho : m.opts c with
  | none => rw [ho] at hx; simp at hx
  | some v => rw [ho] at hx; rw [h v ho]; exact hx

/-- RFC 2132 sections 3.5 to 3.13, 5.8 and 8: a reply that meets the
message and parameter MUSTs keeps the order of every selected address list
and route list. -/
theorem orders_of_must {self : Dhcp.IPv4 → Prop} {want : UInt8 → Option Dhcp.Bytes}
    {s : Dhcp.ServerSend} {m : Dhcp.Message} (hp : Dhcp.ServerParamsMust self want s m)
    (hs : Dhcp.ServerSendMust self s m) :
    Dhcp.PreferenceOrderShould (preferenceOf want) m ∧
      Dhcp.StaticRouteOrderShould (routesOf want) m := by
  have sel : ∀ c, (c ∈ Dhcp.preferenceListed ∨ c = 33) → ∀ x, m.value c = some x →
      valueOf want c = some x := by
    intro c hc
    obtain ⟨hcfg, h58, h59, hnak⟩ := listed_code hc
    exact value_selected (fun v hv => opts_selected hp hs hcfg h58 h59 hnak hv)
  refine ⟨fun c hc l hl => ?_, fun l hl d => ?_⟩
  · have := sel c (Or.inl hc) _ hl
    simp only [preferenceOf, this]
    exact List.Sublist.refl l
  · have := sel 33 (Or.inr rfl) _ hl
    simp only [routesOf, this]
    exact List.Sublist.refl _

/-- Every reply `Dhcp.ServerReplyOk` allows keeps the orders of the values
selected for the client. -/
theorem order_of_reply {self : Dhcp.IPv4 → Prop} {cfg : Dhcp.ServerConfig} {rx : Dhcp.IPv4}
    {db : Dhcp.ServerDb} {req : Dhcp.Message}
    {x : Dhcp.ServerSend × Dhcp.Message × Dhcp.Bytes × Dhcp.Dest}
    (h : Dhcp.ServerReplyOk self cfg rx db req x) : OrderOk cfg rx db req x := by
  obtain ⟨⟨want, hsel, henc⟩, -⟩ := h
  obtain ⟨-, hs, -, ⟨hp, -⟩⟩ := henc
  exact ⟨want, hsel, orders_of_must hp hs⟩

/-! ## Offers let go at a tick -/

/-- Address `a` has timed out at the call from `s` to `s'`: every offer row
held for it in `s` is held until a moment at or before the clock of `s'`. -/
def TimedOut (inst : server.Memory M B O D Pl J) (s s' : server.Server M B O D Pl J)
    (a : Dhcp.IPv4) : Prop :=
  ∀ o ∈ offersOf inst s, ip (num o.address) = a → o.held_until_ms.val ≤ s'.now_ms.val

/-- A `tick` that reports `true` keeps exactly the offers still held at the
new clock. -/
theorem tick_offers {inst : server.Memory M B O D Pl J}
    {config : server.config.Config} {s : server.Server M B O D Pl J} {ms : U64}
    {s' : server.Server M B O D Pl J} (laws : Laws inst) (hinv : Inv inst config s)
    (h : server.Server.tick inst s ms = ok (true, s')) :
    offersOf inst s' = (offersOf inst s).filter (DhcpServerDrop.offerHeld s'.now_ms) := by
  cases hrun : (DhcpEffect.Server.tick_effect inst s ms true s').mp h with
  | @moves left before_s now secs s1 s2 s3 offs offs' back k2 decl decl' back1 k4
      hroom hwithin hbef hclock hsecs hunmExp hunmOff hof hdo hunmProb hde hdd =>
    have hbefv : before_s.val = nowOf s := by
      have ⟨q, hq, hqv⟩ := Library.ok_of_spec (U64.div_spec s.now_ms (y := 1000#u64) (by simp))
      rw [hq] at hbef; cases DhcpServerEffect.ok_inj hbef; simpa [nowOf] using hqv
    have hnowv : now.val = s.now_ms.val + ms.val := by
      have ⟨q, hq, hqv⟩ := Library.ok_of_spec (U64.add_spec (x := s.now_ms) (y := ms) (by
        have hlt := hinv.now
        have ⟨l, hl, hlv, _⟩ := Library.ok_of_spec (U64.sub_spec (x := 4611686018427387904#u64)
          (y := s.now_ms) (by scalar_tac))
        rw [hl] at hroom; cases DhcpServerEffect.ok_inj hroom
        have hle : ms.val ≤ left.val := by
          have : ¬ left.val < ms.val := fun h' => hwithin ((UScalar.lt_equiv _ _).2 h')
          omega
        scalar_tac))
      rw [hq] at hclock; cases DhcpServerEffect.ok_inj hclock; exact hqv
    have hsecsv : secs.val = now.val / 1000 := by
      have ⟨q, hq, hqv⟩ := Library.ok_of_spec (U64.div_spec now (y := 1000#u64) (by simp))
      rw [hq] at hsecs; cases DhcpServerEffect.ok_inj hsecs; exact hqv
    have hle : before_s.val ≤ secs.val := by
      rw [hbefv, hsecsv, hnowv]; unfold nowOf; exact Nat.div_le_div_right (by omega)
    obtain ⟨p1, hp1, hpg1, hpc1⟩ := DhcpServerPlacesInv.unmark_expired_inv inst laws s before_s
      now secs hbefv hsecsv hle hinv.blen hinv.placesGeom hinv.placesCounts
    rw [hp1] at hunmExp; cases DhcpServerEffect.ok_inj hunmExp
    obtain ⟨p2, hp2, hpg2, hpc2⟩ := DhcpServerPlacesInv.unmark_ended_offers_inv inst laws
      { s with now_ms := now, arenas := { s.arenas with places := p1 } } now
      hinv.olen hpg1 hpc1
    rw [hp2] at hunmOff; cases DhcpServerEffect.ok_inj hunmOff
    obtain ⟨so, bo, hro, ⟨hmo, hbo⟩⟩ := laws.offers s.arenas.offers
    rw [hmo, Result.ok.injEq, Prod.mk.injEq] at hof
    obtain ⟨rfl, rfl⟩ := hof
    have hvo := DhcpServerSound.viewOf_of _ _ _ hro
    obtain ⟨k', rows', hspec, ⟨hl', -, htake⟩⟩ :=
      DhcpServerDrop.drop_offers_spec so s.offers_len now (by rw [← hvo]; exact hinv.olen)
    rw [hspec, Result.ok.injEq, Prod.mk.injEq] at hdo
    obtain ⟨rfl, rfl⟩ := hdo
    obtain ⟨p3, hp3, -, -⟩ := DhcpServerPlacesInv.unmark_probation_over_inv inst laws
      { s with
        now_ms := now
        offers_len := k'
        arenas := { s.arenas with offers := bo rows', places := p2 } } secs
      s.config.decline_probation_s hinv.dlen
      (fun d hd => (hinv.declTimes d hd).trans (by change nowOf s ≤ secs.val; rw [← hbefv]; exact hle))
      ⟨hpg2.sum, hpg2.len, hpg2.links⟩ ⟨hpc2.recorded, hpc2.live⟩
    rw [hp3] at hunmProb; cases DhcpServerEffect.ok_inj hunmProb
    have hvo' := DhcpServerSound.viewOf_of _ _ _ (hbo rows' hl')
    simp only [offersOf, hvo', hvo]
    exact htake

/-- RFC 2131 section 3.1 step 2: a `tick` that reports `true` lets go of
every offer whose hold has ended. -/
theorem reclaim_of_tick {inst : server.Memory M B O D Pl J}
    {config : server.config.Config} {s : server.Server M B O D Pl J} {ms : U64}
    {s' : server.Server M B O D Pl J} (laws : Laws inst) (hinv : Inv inst config s)
    (h : server.Server.tick inst s ms = ok (true, s')) :
    Dhcp.OfferReclaimShould (TimedOut inst s s') (dbOf inst s') := by
  intro a ha
  rw [DhcpServerTick.dbOf_offered, tick_offers laws hinv h]
  have : ((offersOf inst s).filter (DhcpServerDrop.offerHeld s'.now_ms)).find?
      (fun o => ip (num o.address) == a) = none := by
    rw [List.find?_eq_none]
    intro o ho hpa
    obtain ⟨hmem, hheld⟩ := List.mem_filter.1 ho
    have hle := ha o hmem (by simpa using hpa)
    simp only [DhcpServerDrop.offerHeld, decide_eq_true_eq] at hheld
    have : s'.now_ms.val < o.held_until_ms.val := hheld
    omega
  rw [this]
  rfl

/-! ## Over every run -/

/-- What the first `n` calls of a run do for the SHOULDs: each `tick`
reporting `true` lets go of the offers that timed out, and each reply keeps
the orders of the selected values. -/
def ShouldsOk (inst : server.Memory M B O D Pl J) (config : server.config.Config)
    (st : Nat → server.Server M B O D Pl J) (call : Nat → Call) (ans : Nat → Returned) (n : Nat) :
    Prop :=
  ∀ i < n,
    (∀ ms, call i = .tick ms → ans i = .ticked true →
      Dhcp.OfferReclaimShould (TimedOut inst (st i) (st (i + 1))) (dbOf inst (st (i + 1)))) ∧
    (∀ payload iface out o out', call i = .recv payload iface out → ans i = .received o out' →
      ∀ x, replyOf (msgOf (octs payload.val)) o out' = some x →
        OrderOk (specCfg config) (ip (num iface)) (dbOf inst (st i)) (msgOf (octs payload.val)) x)

/-- The statement: every run of the translated server from its constructor,
every configuration, meets the SHOULDs of `ShouldsOk`. -/
def MeetsShoulds (inst : server.Memory M B O D Pl J) : Prop :=
  Machines.Storage.SliceLawful inst.coreconvertAsRefSelf_BindingsSliceBindingInst
      inst.coreconvertAsMutSelf_BindingsSliceBindingInst →
  Machines.Storage.SliceLawful inst.coreconvertAsRefSelf_OffersSliceOfferInst
      inst.coreconvertAsMutSelf_OffersSliceOfferInst →
  Machines.Storage.SliceLawful inst.coreconvertAsRefSelf_DeclinedSliceDeclinedInst
      inst.coreconvertAsMutSelf_DeclinedSliceDeclinedInst →
  Machines.Storage.SliceLawful inst.coreconvertAsRefSelf_PlacesSlicePlaceInst
      inst.coreconvertAsMutSelf_PlacesSlicePlaceInst →
  Machines.Storage.SliceLawful inst.coreconvertAsRefSelf_JoinedSliceU8Inst
      inst.coreconvertAsMutSelf_JoinedSliceU8Inst →
  ∀ (config : server.config.Config) (arenas : server.Arenas M B O D Pl J) (now : U64)
    (restored : server.Restored) (s0 : server.Server M B O D Pl J),
    server.Server.new inst config arenas now restored = ok (some s0) →
    ∀ (n : Nat) (st : Nat → server.Server M B O D Pl J) (call : Nat → Call) (ans : Nat → Returned),
      st 0 = s0 → (∀ i < n, Called inst (st i) (call i) (ans i) (st (i + 1))) →
      ShouldsOk inst config st call ans n

/-- Every run of the translated server meets the SHOULDs. -/
theorem server_meets_shoulds (inst : server.Memory M B O D Pl J) :
    MeetsShoulds inst := by
  intro hb ho hd hp hj config arenas now restored s0 hs0 n st call ans hst hcalls i hi
  have laws : Laws inst := ⟨hb, ho, hd, hp, hj⟩
  have hc := DhcpServerTop.server_call_contract inst laws config
  have h0 : Inv inst config (st 0) := hst ▸ DhcpServerRestore.new_contract inst laws config
    arenas now restored s0 hs0
  have hinv : Inv inst config (st i) :=
    (prefix_ok inst config hc st call ans h0 i (fun j hj => hcalls j (by omega))).1
  have hcall := hcalls i hi
  refine ⟨fun ms hci hai => ?_, fun payload iface out o out' hci hai x hx => ?_⟩
  · rw [hci, hai] at hcall
    exact reclaim_of_tick laws hinv hcall
  · obtain ⟨_, _, _, hok⟩ := hc _ _ _ _ hinv hcall
    rw [hci, hai] at hok
    cases o with
    | Reply len dest =>
      simp only [stepOf] at hok
      exact order_of_reply (hok.1.2 x hx)
    | Commit row len dest =>
      simp only [stepOf] at hok
      exact order_of_reply (hok.1.2 x hx)
    | _ => simp [replyOf] at hx

end DhcpServerShould
