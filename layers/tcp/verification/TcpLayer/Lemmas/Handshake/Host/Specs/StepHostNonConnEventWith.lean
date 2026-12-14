import TcpSegment
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSerialEquivalence
import TcpProtoSpec.Cubic
import TcpProtoSpec.Progress
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.ClockFrame
import TcpLayer.Lemmas.Handshake.Host.Specs.CallOpenActiveRefusedListen
import TcpLayer.Lemmas.Handshake.Specs.MatchesPeerSpec
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Inv.TopInv.RowsInvKeep
import TcpLayer.Lemmas.Frame.ToListen
import TcpLayer.Lemmas.Handshake.Host.Log.NonConnHandoff
import TcpLayer.Lemmas.Frame.Rows.Same
import TcpLayer.Lemmas.Cookie.NoRebuilt
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Cookie.OpensInsert

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopHandshakeSpecs
open TcpLayerTopHandshakeRowSpecs TcpLayerTopHandshakeHostLog

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeHostSpecs

variable {cookies : Option TcpProtoSpec.Cookie.Tag}

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)

variable {M Bf Rn Rw Ow : Type}

/-- Insert a non-connection event while keeping the existing record reads and handoffs. -/
theorem hostReads_insert_non_conn {Secret : Type} {cfgOf : Secret → LocalConfig}
    {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {pre post : List (HostEv Msg)} {cs' : Nat → List (Inc Msg)} {he : HostEv Msg} {t : Nat}
    (hreads_p : HostReads cfgOf secret tolPpm cfg (pre ++ post) cs' cookies)
    (complete : TcpLayerTopFrameToListen.HandOffsComplete pre)
    (closed : TcpLayerCookieOpens.OpensClosed pre)
    (hnc : ∀ nm x, he ≠ .conn nm x)
    (htime : he.time = some t)
    (hhost_le : ∀ a ∈ pre, ∀ ta, a.time = some ta → ta ≤ t)
    (hpost_ge : ∀ b ∈ post, ∀ tb, b.time = some tb → t ≤ tb)
    (eventOk : EvOk (cfgOf secret).mmsSAtOpen cs' pre he (cfgOf secret).dropListenSynFin
      (cookies.map fun tag => ⟨tag, (cfgOf secret).mmsR⟩))
    (portInUse : ∀ t aw la, he = .refused t aw la .portInUse →
        ∃ nm ∈ HostForm.names pre, ∃ c evs,
          current (cs' nm) (HostForm.subLog nm pre).length = some (c, evs) ∧
          ended (proj (entries evs)) = false ∧
          phase c.agreed (proj (entries evs)) ≠ .synSent ∧
          phase c.agreed (proj (entries evs)) ≠ .synReceived ∧
          ((phase c.agreed (proj (entries evs)) = .start ∧ listens evs = true ∧
              ∃ aw', HostForm.awaitsAt nm pre = some aw' ∧ aw'.port = aw.port) ∨
           (phase c.agreed (proj (entries evs)) ≠ .start ∧ c.pair.localSocket.port = aw.port))) :
    HostReads cfgOf secret tolPpm cfg (pre ++ [he] ++ post) cs' cookies := by
  obtain ⟨hrec, hev_all, hopen_ok, huniq_tcb, hact_open, htoL, hpw, hho⟩ := hreads_p
  refine ⟨fun nm hnm => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [names_insert_non_conn _ post he hnc] at hnm
    rw [subLog_insert_non_conn nm _ post he hnc, hostStaleOffer_insert_non_conn cs' _ post he hnc,
      hostHandedOff_insert_non_conn _ post cs' he hnc complete]
    exact hrec nm hnm
  · intro i e hi
    by_cases hlt : i < pre.length
    · have hlt1 : i < (pre ++ [he]).length := by simp; omega
      rw [List.getElem?_append_left hlt1, List.getElem?_append_left hlt] at hi
      rw [List.take_append_of_le_length (by simp; omega), List.take_append_of_le_length (Nat.le_of_lt hlt)]
      have hi' : (pre ++ post)[i]? = some e := by rwa [List.getElem?_append_left hlt]
      have := hev_all i e hi'
      rwa [List.take_append_of_le_length (Nat.le_of_lt hlt)] at this
    · by_cases heq : i = pre.length
      · subst heq
        have hlt1 : pre.length < (pre ++ [he]).length := by simp
        rw [List.getElem?_append_left hlt1, List.getElem?_append_right (Nat.le_refl _)] at hi
        simp at hi; subst hi
        rw [List.take_append_of_le_length (by simp), List.take_left]
        exact eventOk
      · have hgt : pre.length + 1 ≤ i := by omega
        have hlen1 : (pre ++ [he]).length = pre.length + 1 := by simp
        rw [List.getElem?_append_right (by omega)] at hi
        rw [hlen1] at hi
        have hi' : (pre ++ post)[i - 1]? = some e := by
          rw [List.getElem?_append_right (by omega)]
          have : i - 1 - pre.length = i - (pre.length + 1) := by omega
          rwa [this]
        obtain ⟨htake1, htake2⟩ :=
          take_after_host_insert pre post he (i := i - 1) (by omega)
        rw [show i - 1 + 1 = i by omega] at htake1
        dsimp only [Option.map]
        rw [htake1, evOk_insert_non_conn cs' _ _ he e hnc, ← htake2]
        exact hev_all (i - 1) e hi'
  · constructor
    · intro i nm x hi hop j hj x'
      by_cases hlt : i < pre.length
      · have hlt1 : i < (pre ++ [he]).length := by simp; omega
        rw [List.getElem?_append_left hlt1, List.getElem?_append_left hlt] at hi
        have hi' : (pre ++ post)[i]? = some (.conn nm x) := by
          rwa [List.getElem?_append_left hlt]
        have hj_lt : j < pre.length := Nat.lt_trans hj hlt
        have hj1 : j < (pre ++ [he]).length := by simp; omega
        rw [List.getElem?_append_left hj1, List.getElem?_append_left hj_lt]
        have := hopen_ok.1 i nm x hi' hop j hj x'
        rwa [List.getElem?_append_left hj_lt] at this
      · by_cases heq : i = pre.length
        · subst heq
          have hlt1 : pre.length < (pre ++ [he]).length := by simp
          rw [List.getElem?_append_left hlt1, List.getElem?_append_right (Nat.le_refl _)] at hi
          simp at hi
          exact False.elim (hnc nm x hi)
        · have hlen1 : (pre ++ [he]).length = pre.length + 1 := by simp
          rw [List.getElem?_append_right (by omega), hlen1] at hi
          have hi' : (pre ++ post)[i - 1]? = some (.conn nm x) := by
            rw [List.getElem?_append_right (by omega)]
            have : i - 1 - pre.length = i - (pre.length + 1) := by omega
            rwa [this]
          by_cases hj_lt : j < pre.length
          · have hj1 : j < (pre ++ [he]).length := by simp; omega
            rw [List.getElem?_append_left hj1, List.getElem?_append_left hj_lt]
            have := hopen_ok.1 (i - 1) nm x hi' hop j (by omega) x'
            rwa [List.getElem?_append_left hj_lt] at this
          · by_cases hj_eq : j = pre.length
            · subst hj_eq
              have hj1 : pre.length < (pre ++ [he]).length := by simp
              rw [List.getElem?_append_left hj1, List.getElem?_append_right (Nat.le_refl _)]
              intro hcon; simp at hcon; exact hnc nm x' hcon
            · rw [List.getElem?_append_right (by omega), hlen1]
              have := hopen_ok.1 (i - 1) nm x hi' hop (j - 1) (by omega) x'
              rw [List.getElem?_append_right (by omega)] at this
              have hsub : j - 1 - pre.length = j - (pre.length + 1) := by omega
              rwa [hsub] at this
    · intro i t0 aw la hi
      by_cases hlt : i < pre.length
      · have hlt1 : i < (pre ++ [he]).length := by simp; omega
        rw [List.getElem?_append_left hlt1, List.getElem?_append_left hlt] at hi
        have hi' : (pre ++ post)[i]? = some (.refused t0 aw la .portInUse) := by
          rwa [List.getElem?_append_left hlt]
        rw [List.take_append_of_le_length (by simp; omega), List.take_append_of_le_length (Nat.le_of_lt hlt)]
        have := hopen_ok.2 i t0 aw la hi'
        rwa [List.take_append_of_le_length (Nat.le_of_lt hlt)] at this
      · by_cases heq : i = pre.length
        · subst heq
          have hlt1 : pre.length < (pre ++ [he]).length := by simp
          rw [List.getElem?_append_left hlt1, List.getElem?_append_right (Nat.le_refl _)] at hi
          simp at hi
          rw [List.take_append_of_le_length (by simp), List.take_left]
          exact portInUse t0 aw la hi
        · have hlen1 : (pre ++ [he]).length = pre.length + 1 := by simp
          rw [List.getElem?_append_right (by omega), hlen1] at hi
          have hi' : (pre ++ post)[i - 1]? = some (.refused t0 aw la .portInUse) := by
            rw [List.getElem?_append_right (by omega)]
            have : i - 1 - pre.length = i - (pre.length + 1) := by omega
            rwa [this]
          obtain ⟨htake1, htake2⟩ :=
            take_after_host_insert pre post he (i := i - 1) (by omega)
          rw [show i - 1 + 1 = i by omega] at htake1
          have hres := hopen_ok.2 (i - 1) t0 aw la hi'
          rw [htake2] at hres
          rw [htake1]
          obtain ⟨nm, hnm, c, evs, hcur, hend, hns, hnr, hdisj⟩ := hres
          refine ⟨nm, ?_, c, evs, ?_, hend, hns, hnr, ?_⟩
          · rwa [names_insert_non_conn _ _ he hnc]
          · rwa [subLog_insert_non_conn nm _ _ he hnc]
          · rcases hdisj with ⟨hph, hlis, aw', haw', hport⟩ | hne
            · left; exact ⟨hph, hlis, aw', by rwa [awaitsAt_insert_non_conn nm _ _ he hnc], hport⟩
            · right; exact hne
  · intro i nm₁ nm₂ p hne
    by_cases hle : i ≤ pre.length
    · rw [List.take_append_of_le_length (by simp; omega), List.take_append_of_le_length hle]
      have := huniq_tcb i nm₁ nm₂ p hne
      rwa [List.take_append_of_le_length hle] at this
    · have hlen1 : (pre ++ [he]).length = pre.length + 1 := by simp
      obtain ⟨htake1, htake2⟩ :=
        take_after_host_insert pre post he (i := i - 1) (by omega)
      rw [show i - 1 + 1 = i by omega] at htake1
      rw [htake1, recordAt_insert_non_conn cs' _ _ he hnc nm₁,
        recordAt_insert_non_conn cs' _ _ he hnc nm₂, ← htake2]
      exact huniq_tcb (i - 1) nm₁ nm₂ p hne
  · intro i nm x t0 la b0 r0 p hi hx hp nm' hne
    by_cases hlt : i < pre.length
    · have hlt1 : i < (pre ++ [he]).length := by simp; omega
      rw [List.getElem?_append_left hlt1, List.getElem?_append_left hlt] at hi
      have hi' : (pre ++ post)[i]? = some (.conn nm x) := by
        rwa [List.getElem?_append_left hlt]
      rw [List.take_append_of_le_length (by simp; omega), List.take_append_of_le_length (Nat.le_of_lt hlt)] at hp ⊢
      have := hact_open i nm x t0 la b0 r0 p hi' hx
        (by rwa [List.take_append_of_le_length (Nat.le_of_lt hlt)]) nm' hne
      rwa [List.take_append_of_le_length (Nat.le_of_lt hlt)] at this
    · by_cases heq : i = pre.length
      · subst heq
        have hlt1 : pre.length < (pre ++ [he]).length := by simp
        rw [List.getElem?_append_left hlt1, List.getElem?_append_right (Nat.le_refl _)] at hi
        simp at hi
        exact False.elim (hnc nm x hi)
      · have hlen1 : (pre ++ [he]).length = pre.length + 1 := by simp
        rw [List.getElem?_append_right (by omega), hlen1] at hi
        have hi' : (pre ++ post)[i - 1]? = some (.conn nm x) := by
          rw [List.getElem?_append_right (by omega)]
          have : i - 1 - pre.length = i - (pre.length + 1) := by omega
          rwa [this]
        obtain ⟨htake1, htake2⟩ :=
          take_after_host_insert pre post he (i := i - 1) (by omega)
        rw [show i - 1 + 1 = i by omega] at htake1
        rw [htake1, subLog_insert_non_conn nm _ _ he hnc, ← htake2] at hp
        rw [htake1, recordAt_insert_non_conn cs' _ _ he hnc nm', ← htake2]
        exact hact_open (i - 1) nm x t0 la b0 r0 p hi' hx hp nm' hne
  · exact TcpLayerTopFrameToListen.toListenOk_same htoL
      (fun n hn => by rwa [names_insert_non_conn _ post he hnc] at hn) (fun _ _ => rfl)
  · rw [List.pairwise_append] at hpw
    rw [List.pairwise_append, List.pairwise_append]
    refine ⟨⟨hpw.1, List.pairwise_singleton _ _, fun a ha b hb ta tb hta htb => ?_⟩,
      hpw.2.1, fun a ha b hb ta tb hta htb => ?_⟩
    · rw [List.mem_singleton] at hb; subst hb
      rw [htime] at htb; cases htb
      exact hhost_le a ha ta hta
    · rcases List.mem_append.mp ha with ha' | ha'
      · exact hpw.2.2 a ha' b hb ta tb hta htb
      · rw [List.mem_singleton] at ha'; subst ha'
        rw [htime] at hta; cases hta
        exact hpost_ge b hb tb htb
  · exact ⟨(handOffsOk_insert_non_conn_iff _ post cs' he hnc complete).mpr hho.1,
      TcpLayerCookieOpens.cookieOpensOk_insert_non_conn hnc closed hho.2⟩

/-- Append a non-connection event that cannot be a port collision refusal. -/
theorem hostReads_snoc_non_conn {Secret : Type} {cfgOf : Secret → LocalConfig}
    {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {pre : List (HostEv Msg)} {cs : Nat → List (Inc Msg)} {he : HostEv Msg} {t : Nat}
    (reads : HostReads cfgOf secret tolPpm cfg pre cs cookies)
    (complete : TcpLayerTopFrameToListen.HandOffsComplete pre)
    (nonConn : ∀ nm x, he ≠ .conn nm x)
    (time : he.time = some t)
    (preTime : ∀ a ∈ pre, ∀ ta, a.time = some ta → ta ≤ t)
    (eventOk : EvOk (cfgOf secret).mmsSAtOpen cs pre he (cfgOf secret).dropListenSynFin
      (cookies.map fun tag => ⟨tag, (cfgOf secret).mmsR⟩))
    (noPortInUse : ∀ t aw la, he ≠ .refused t aw la .portInUse) :
    HostReads cfgOf secret tolPpm cfg (pre ++ [he]) cs cookies := by
  have source : HostReads cfgOf secret tolPpm cfg (pre ++ []) cs cookies := by
    simpa only [List.append_nil] using reads
  simpa only [List.append_nil] using
    hostReads_insert_non_conn source complete
      (TcpLayerCookieOpens.opensClosed_of reads.2.cookieOpensOk) nonConn time preTime
      (fun _ member => False.elim (List.not_mem_nil member)) eventOk
      (fun t aw la same => (noPortInUse t aw la same).elim)

/-- Step `TcpTopRel`, `At`, and `OnTime` across any single `.host he` event
where `he` is NOT `.conn` and carries no deferred reply (`.discarded`,
`.ignored`, `.refused`, or reply-free `.closed`/`.listen`), while advancing
`s.clock` to `eff` (`eff.val = max s.clock.val (callTime now)`). -/
theorem step_host_non_conn_event_with {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h xs : List LayerEv}
    (now eff : U64) (he : HostEv Msg)
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (heff : eff.val = max s.clock.val (callTime now))
    (hhost_le : ∀ a ∈ toHostLog l, ∀ ta, a.time = some ta →
      ta ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    (hnc : ∀ nm x, he ≠ .conn nm x)
    (hnorep : noDeferredReply he = true)
    (htime : he.time = some ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now))
    (hevok : ∀ post cs,
      HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l ++ post) cs (tcpCookieTags cookieKey) →
      EvOk (tcpLocalConfigOf config.receive_bytes deviceMtu key).mmsSAtOpen cs (toHostLog l) he true
        ((tcpCookieTags cookieKey).map fun tag => ⟨tag, (tcpLocalConfigOf config.receive_bytes deviceMtu key).mmsR⟩))
    (hport_in_use : ∀ t aw la, he = .refused t aw la .portInUse →
      ∀ post cs,
        HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l ++ post) cs (tcpCookieTags cookieKey) →
        let pre := toHostLog l
        ∃ nm ∈ HostForm.names pre, ∃ c evs,
          current (cs nm) (HostForm.subLog nm pre).length = some (c, evs) ∧
          ended (proj (entries evs)) = false ∧
          phase c.agreed (proj (entries evs)) ≠ .synSent ∧
          phase c.agreed (proj (entries evs)) ≠ .synReceived ∧
          ((phase c.agreed (proj (entries evs)) = .start ∧ listens evs = true ∧
              ∃ aw', HostForm.awaitsAt nm pre = some aw' ∧ aw'.port = aw.port) ∨
           (phase c.agreed (proj (entries evs)) ≠ .start ∧ c.pair.localSocket.port = aw.port)))
    (hbelow : (CallsEv.host he).below = tookBelow tcpReading h xs)
    (habove : (CallsEv.host he).above = tookAbove tcpReading h xs)
    (hup : List.Forall₂ tcpReading.up (ups xs) (CallsEv.host he).up)
    (hdown : List.Forall₂ tcpReading.down (downs xs) (CallsEv.host he).down)
    {cs : Nat → List (Inc Msg)}
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hrows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hnb : NotBeforeInv deviceMtu mem laws s cs l) (hdue : DueInv deviceMtu mem laws s cs l) :
    TcpTopRel mem laws config key cookieKey deviceMtu { s with clock := eff } (l ++ [.host he]) (h ++ xs) ∧
    (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) [.host he] ∧
    OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l [.host he]
      ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
      ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) ∧
    HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (l ++ [.host he])) cs (tcpCookieTags cookieKey) ∧
    RowsInv mem laws config key cookieKey deviceMtu { s with clock := eff } cs (l ++ [.host he]) ∧
    NotBeforeInv deviceMtu mem laws { s with clock := eff } cs (l ++ [.host he]) ∧
    DueInv deviceMtu mem laws { s with clock := eff } cs (l ++ [.host he]) := by
  let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
  let t := r.clock l now
  have hle_lat : r.latest l ≤ t := Nat.le_max_right _ _
  have hlat_le : r.latest l ≤ r.latest (l ++ [.host he]) :=
    latest_append_snoc (cookieKey := cookieKey) (deviceMtu := deviceMtu) l (.host he)
  have hthl : toHostLog (l ++ [.host he]) = toHostLog l ++ [he] := by
    rw [toHostLog_append]; rfl
  have hnames : HostForm.names (toHostLog (l ++ [.host he])) = HostForm.names (toHostLog l) := by
    rw [hthl]; exact names_snoc_non_conn _ he hnc
  have hnd' : NonDecreasing (l ++ [.host he]) :=
    nonDecreasing_snoc_ev hRel.clock_inv.non_decreasing (by simpa [CallsEv.time] using htime) hle_lat
  have hostReads_insert (post : List (HostEv Msg)) (cs' : Nat → List (Inc Msg))
      (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
        (toHostLog l ++ post) cs' (tcpCookieTags cookieKey))
      (postTime : ∀ b ∈ post, ∀ tb, b.time = some tb → t ≤ tb) :=
    hostReads_insert_non_conn reads hrows.handOffs_complete
      (TcpLayerCookieOpens.opensClosed_of hreads.2.cookieOpensOk) hnc htime hhost_le postTime
      (hevok post cs' reads) (fun t aw la same => hport_in_use t aw la same post cs' reads)
  have hreads' : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (l ++ [.host he])) cs (tcpCookieTags cookieKey) := by
    rw [hthl]
    have h1 := hostReads_insert [] cs (by simpa using hreads) (fun _ h => by cases h)
    simpa using h1
  have howed_eq : owedState (l ++ [.host he]) = owedState l := by
    unfold owedState
    rw [owedFrom_append]
    cases hq : owedFrom OwedState.empty l with
    | none => rfl
    | some st => simp [owedFrom, HostCalls.owedStep, hnorep]
  have hrep_eq : pendingReports (l ++ [.host he]) = pendingReports l := by
    unfold pendingReports
    rw [pendingReportsFrom_append]
    cases hpr : pendingReportsFrom [] l with
    | none => rfl
    | some prs => simp [pendingReportsFrom, HostCalls.reportsStep]
  have hclk_le : s.clock.val ≤ eff.val := by rw [heff]; exact Nat.le_max_left _ _
  have hlat_eq : r.latest (l ++ [.host he]) = t := by
    have hlat_app : ∀ (a b : List (CallsEv Msg)), r.latest (a ++ b) = max (r.latest a) (r.latest b) := by
      intro a b
      induction a with
      | nil => simp [Rfc.latest]
      | cons x rest ih => simp only [List.cons_append, Rfc.latest, ih, Nat.max_assoc]
    rw [hlat_app]
    have hsing : r.latest [.host he] = t := by
      have ht_ev : r.time (.host he) = some t := htime
      simp only [Rfc.latest, ht_ev, Option.getD_some, Nat.max_zero]
    rw [hsing, Nat.max_eq_right hle_lat]
  have hclk_eq : eff.val = r.latest (l ++ [.host he]) := by
    rw [hlat_eq, heff, hRel.clock_inv.clock_eq]
    show max (r.latest l) (callTime now) = max (callTime now) (r.latest l)
    exact Nat.max_comm _ _
  have hostReads_drop : ∀ (post : List (HostEv Msg)) (cs' : Nat → List (Inc Msg)),
      HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
        (toHostLog l ++ [he] ++ post) cs' (tcpCookieTags cookieKey) →
      HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
        (toHostLog l ++ post) cs' (tcpCookieTags cookieKey) := by
    intro post cs' hreads_p
    obtain ⟨hrec, hev_all, hopen_ok, huniq_tcb, hact_open, htoL, hpw, hho⟩ := hreads_p
    have hlen1 : (toHostLog l ++ [he]).length = (toHostLog l).length + 1 := by simp
    refine ⟨fun nm hnm => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← names_insert_non_conn _ post he hnc] at hnm
      rw [← subLog_insert_non_conn nm _ post he hnc]
      simpa only [hostStaleOffer_insert_non_conn cs' _ post he hnc,
        hostHandedOff_insert_non_conn _ post cs' he hnc hrows.handOffs_complete] using hrec nm hnm
    · intro i e hi
      by_cases hlt : i < (toHostLog l).length
      · have hlt1 : i < (toHostLog l ++ [he]).length := by simp; omega
        rw [List.getElem?_append_left hlt] at hi
        have hi' : (toHostLog l ++ [he] ++ post)[i]? = some e := by
          rw [List.getElem?_append_left hlt1, List.getElem?_append_left hlt]; exact hi
        have h0 := hev_all i e hi'
        rw [List.take_append_of_le_length (by simp; omega), List.take_append_of_le_length (Nat.le_of_lt hlt)] at h0
        rwa [List.take_append_of_le_length (Nat.le_of_lt hlt)]
      · have hi' : (toHostLog l ++ [he] ++ post)[i + 1]? = some e := by
          rw [List.getElem?_append_right (by omega), hlen1]
          rw [List.getElem?_append_right (by omega)] at hi
          have : i + 1 - ((toHostLog l).length + 1) = i - (toHostLog l).length := by omega
          rwa [this]
        obtain ⟨htake1, htake2⟩ :=
          take_after_host_insert (toHostLog l) post he (i := i) (by omega)
        have h0 := hev_all (i + 1) e hi'
        dsimp only [Option.map] at h0
        rw [htake1, evOk_insert_non_conn cs' _ _ he e hnc, ← htake2] at h0
        exact h0
    · constructor
      · intro i nm x hi hop j hj x'
        by_cases hlt : i < (toHostLog l).length
        · have hlt1 : i < (toHostLog l ++ [he]).length := by simp; omega
          rw [List.getElem?_append_left hlt] at hi
          have hi' : (toHostLog l ++ [he] ++ post)[i]? = some (.conn nm x) := by
            rw [List.getElem?_append_left hlt1, List.getElem?_append_left hlt]; exact hi
          have hj_lt : j < (toHostLog l).length := Nat.lt_trans hj hlt
          have hj1 : j < (toHostLog l ++ [he]).length := by simp; omega
          have h0 := hopen_ok.1 i nm x hi' hop j hj x'
          rw [List.getElem?_append_left hj1, List.getElem?_append_left hj_lt] at h0
          rwa [List.getElem?_append_left hj_lt]
        · have hi' : (toHostLog l ++ [he] ++ post)[i + 1]? = some (.conn nm x) := by
            rw [List.getElem?_append_right (by omega), hlen1]
            rw [List.getElem?_append_right (by omega)] at hi
            have : i + 1 - ((toHostLog l).length + 1) = i - (toHostLog l).length := by omega
            rwa [this]
          by_cases hj_lt : j < (toHostLog l).length
          · have hj1 : j < (toHostLog l ++ [he]).length := by simp; omega
            have h0 := hopen_ok.1 (i + 1) nm x hi' hop j (by omega) x'
            rw [List.getElem?_append_left hj1, List.getElem?_append_left hj_lt] at h0
            rwa [List.getElem?_append_left hj_lt]
          · have h0 := hopen_ok.1 (i + 1) nm x hi' hop (j + 1) (by omega) x'
            rw [List.getElem?_append_right (by omega), hlen1] at h0
            have : j + 1 - ((toHostLog l).length + 1) = j - (toHostLog l).length := by omega
            rw [this] at h0
            rwa [List.getElem?_append_right (by omega)]
      · intro i t0 aw la hi
        by_cases hlt : i < (toHostLog l).length
        · have hlt1 : i < (toHostLog l ++ [he]).length := by simp; omega
          rw [List.getElem?_append_left hlt] at hi
          have hi' : (toHostLog l ++ [he] ++ post)[i]? = some (.refused t0 aw la .portInUse) := by
            rw [List.getElem?_append_left hlt1, List.getElem?_append_left hlt]; exact hi
          have h0 := hopen_ok.2 i t0 aw la hi'
          rw [List.take_append_of_le_length (by simp; omega), List.take_append_of_le_length (Nat.le_of_lt hlt)] at h0
          rwa [List.take_append_of_le_length (Nat.le_of_lt hlt)]
        · have hi' : (toHostLog l ++ [he] ++ post)[i + 1]? = some (.refused t0 aw la .portInUse) := by
            rw [List.getElem?_append_right (by omega), hlen1]
            rw [List.getElem?_append_right (by omega)] at hi
            have : i + 1 - ((toHostLog l).length + 1) = i - (toHostLog l).length := by omega
            rwa [this]
          obtain ⟨htake1, htake2⟩ :=
            take_after_host_insert (toHostLog l) post he (i := i) (by omega)
          have hres := hopen_ok.2 (i + 1) t0 aw la hi'
          rw [htake1] at hres
          rw [htake2]
          obtain ⟨nm, hnm, c, evs, hcur, hend, hns, hnr, hdisj⟩ := hres
          refine ⟨nm, ?_, c, evs, ?_, hend, hns, hnr, ?_⟩
          · rwa [names_insert_non_conn _ _ he hnc] at hnm
          · rwa [subLog_insert_non_conn nm _ _ he hnc] at hcur
          · rcases hdisj with ⟨hph, hlis, aw', haw', hport⟩ | hne
            · left; exact ⟨hph, hlis, aw', by rwa [awaitsAt_insert_non_conn nm _ _ he hnc] at haw', hport⟩
            · right; exact hne
    · intro i nm₁ nm₂ p hne
      by_cases hle : i ≤ (toHostLog l).length
      · have h0 := huniq_tcb i nm₁ nm₂ p hne
        rw [List.take_append_of_le_length (by simp; omega), List.take_append_of_le_length hle] at h0
        rwa [List.take_append_of_le_length hle]
      · obtain ⟨htake1, htake2⟩ :=
          take_after_host_insert (toHostLog l) post he (i := i) (by omega)
        have h0 := huniq_tcb (i + 1) nm₁ nm₂ p hne
        rw [htake1, recordAt_insert_non_conn cs' _ _ he hnc nm₁,
          recordAt_insert_non_conn cs' _ _ he hnc nm₂, ← htake2] at h0
        exact h0
    · intro i nm x t0 la b0 r0 p hi hx hp nm' hne
      by_cases hlt : i < (toHostLog l).length
      · have hlt1 : i < (toHostLog l ++ [he]).length := by simp; omega
        rw [List.getElem?_append_left hlt] at hi
        have hi' : (toHostLog l ++ [he] ++ post)[i]? = some (.conn nm x) := by
          rw [List.getElem?_append_left hlt1, List.getElem?_append_left hlt]; exact hi
        rw [List.take_append_of_le_length (Nat.le_of_lt hlt)] at hp ⊢
        have h0 := hact_open i nm x t0 la b0 r0 p hi' hx
          (by rwa [List.take_append_of_le_length (by simp; omega), List.take_append_of_le_length (Nat.le_of_lt hlt)]) nm' hne
        rwa [List.take_append_of_le_length (by simp; omega), List.take_append_of_le_length (Nat.le_of_lt hlt)] at h0
      · have hi' : (toHostLog l ++ [he] ++ post)[i + 1]? = some (.conn nm x) := by
          rw [List.getElem?_append_right (by omega), hlen1]
          rw [List.getElem?_append_right (by omega)] at hi
          have : i + 1 - ((toHostLog l).length + 1) = i - (toHostLog l).length := by omega
          rwa [this]
        obtain ⟨htake1, htake2⟩ :=
          take_after_host_insert (toHostLog l) post he (i := i) (by omega)
        have hp' : x.pair = some p ∨ ∃ c, incAt (cs' nm) (HostForm.subLog nm ((toHostLog l ++ [he] ++ post).take (i + 1))).length = some c ∧ c.pair = p := by
          rwa [htake1, subLog_insert_non_conn nm _ _ he hnc, ← htake2]
        have h0 := hact_open (i + 1) nm x t0 la b0 r0 p hi' hx hp' nm' hne
        rwa [htake1, recordAt_insert_non_conn cs' _ _ he hnc nm', ← htake2] at h0
    · exact TcpLayerTopFrameToListen.toListenOk_same htoL
        (fun n hn => by rwa [← names_insert_non_conn _ post he hnc] at hn) (fun _ _ => rfl)
    · rw [List.pairwise_append, List.pairwise_append] at hpw
      rw [List.pairwise_append]
      exact ⟨hpw.1.1, hpw.2.1, fun a ha b hb ta tb hta htb => hpw.2.2 a (List.mem_append_left _ ha) b hb ta tb hta htb⟩
    · exact ⟨(handOffsOk_insert_non_conn_iff _ post cs' he hnc hrows.handOffs_complete).mp hho.1,
        TcpLayerCookieOpens.cookieOpensOk_drop_non_conn hnc hho.2⟩
  have icmpAppend : ∀ {pre : List (CallsEv Msg)},
      UnmatchedIcmpOk (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig pre (tcpCookieTags cookieKey) →
      UnmatchedIcmpOk (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
        (pre ++ [.host he]) (tcpCookieTags cookieKey) :=
    fun prior => unmatchedIcmpOk_append prior (by simp)
  have icmpInsert (post : List (CallsEv Msg))
      (postTime : ∀ b ∈ toHostLog post, ∀ tb, b.time = some tb → t ≤ tb) :
      UnmatchedIcmpOk (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
          ((l ++ [.host he]) ++ post) (tcpCookieTags cookieKey) ↔
        UnmatchedIcmpOk (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (l ++ post) (tcpCookieTags cookieKey) := by
    have takeTime (i : Nat) : ∀ b ∈ toHostLog (post.take i), ∀ tb, b.time = some tb → t ≤ tb := by
      intro b member tb time
      apply postTime b _ tb time
      rw [← List.take_append_drop i post, toHostLog_append]
      exact List.mem_append_left _ member
    rw [unmatchedIcmpOk_append_iff (cookieKey := cookieKey) (deviceMtu := deviceMtu), unmatchedIcmpOk_append_iff (cookieKey := cookieKey) (deviceMtu := deviceMtu) (pre := l) (post := post)]
    constructor
    · rintro ⟨before, later⟩
      refine ⟨(unmatchedIcmpOk_append_iff.mp before).1, ?_⟩
      intro i ti e atIndex protocol pair quote cs' reads
      rw [toHostLog_append] at reads ⊢
      have matched := hostReads_insert (toHostLog (post.take i)) cs' reads (takeTime i)
      have unmatched := later i ti e atIndex protocol pair quote cs' (by
        rw [toHostLog_append, hthl]
        exact matched)
      rwa [toHostLog_append, hthl, held_insert_non_conn cs' _ _ he hnc] at unmatched
    · rintro ⟨before, later⟩
      refine ⟨icmpAppend before, ?_⟩
      intro i ti e atIndex protocol pair quote cs' reads
      rw [toHostLog_append, hthl] at reads ⊢
      rw [held_insert_non_conn cs' _ _ he hnc]
      simpa only [toHostLog_append] using (later i ti e atIndex protocol pair quote cs' (by
        rw [toHostLog_append]
        exact hostReads_drop (toHostLog (post.take i)) cs' reads))
  have throttleInsert (post : List (CallsEv Msg))
      (postTime : ∀ b ∈ toHostLog post, ∀ tb, b.time = some tb → t ≤ tb) :
      HostChallengeThrottleOk (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
          ((l ++ [.host he]) ++ post) (tcpCookieTags cookieKey) ↔
        HostChallengeThrottleOk (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
          (l ++ post) (tcpCookieTags cookieKey) := by
    have connectionMember (nm : Nat) (tag : Tagged Msg) :
        HostEv.conn nm tag ∈ toHostLog ((l ++ [.host he]) ++ post) ↔
          HostEv.conn nm tag ∈ toHostLog (l ++ post) := by
      simp only [toHostLog_append, hthl, List.mem_append, List.mem_singleton]
      constructor
      · rintro ((before | same) | after)
        · exact Or.inl before
        · exact False.elim (hnc nm tag same.symm)
        · exact Or.inr after
      · rintro (before | after)
        · exact Or.inl (Or.inl before)
        · exact Or.inr after
    constructor
    · intro throttle cs' reads i nm tag rx more index entry withheld
      obtain ⟨j, index'⟩ := List.mem_iff_getElem?.mp
        ((connectionMember nm tag).mpr (List.mem_of_getElem? index))
      rw [toHostLog_append] at reads
      obtain ⟨_, _, limit, _⟩ := throttle cs' (by
        rw [toHostLog_append, hthl]
        exact hostReads_insert (toHostLog post) cs' reads postTime)
        j nm tag rx more index' entry withheld
      cases limit
    · intro throttle cs' reads i nm tag rx more index entry withheld
      obtain ⟨j, index'⟩ := List.mem_iff_getElem?.mp
        ((connectionMember nm tag).mp (List.mem_of_getElem? index))
      rw [toHostLog_append, hthl] at reads
      obtain ⟨_, _, limit, _⟩ := throttle cs' (by
        rw [toHostLog_append]
        exact hostReads_drop (toHostLog post) cs' reads)
        j nm tag rx more index' entry withheld
      cases limit
  have pathInsert (post : List (CallsEv Msg))
      (postTime : ∀ b ∈ toHostLog post, ∀ tb, b.time = some tb → t ≤ tb) :
      PathLimitOk (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
          ((l ++ [.host he]) ++ post) (tcpCookieTags cookieKey) ↔
        PathLimitOk (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
          (l ++ post) (tcpCookieTags cookieKey) := by
    have tk : ∀ (a r : List (CallsEv Msg)) (j : Nat), (a ++ r).take (a.length + j) = a ++ r.take j := by
      intro a r j
      rw [List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left]
    have lowers : ∀ (cs' : Nat → List (Inc Msg)) (k : Nat) nm pair limit,
        lowersPath (tcpLocalConfigOf config.receive_bytes deviceMtu key) cs'
            (toHostLog l ++ [he] ++ toHostLog (post.take k)) nm pair limit =
          lowersPath (tcpLocalConfigOf config.receive_bytes deviceMtu key) cs'
            (toHostLog l ++ toHostLog (post.take k)) nm pair limit := by
      intro cs' k nm pair limit
      unfold lowersPath
      rw [subLog_insert_non_conn nm _ _ he hnc]
    have postTake : ∀ k, ∀ b ∈ toHostLog (post.take k), ∀ tb, b.time = some tb → t ≤ tb := by
      intro k b hb tb htb
      apply postTime b _ tb htb
      rw [← List.take_append_drop k post, toHostLog_append]
      exact List.mem_append_left _ hb
    have hostIns : ∀ k, toHostLog (((l ++ [CallsEv.host he]) ++ post).take (l.length + 1 + k)) =
        toHostLog l ++ [he] ++ toHostLog (post.take k) := by
      intro k
      have h1 : ((l ++ [CallsEv.host he]) ++ post).take (l.length + 1 + k) =
          (l ++ [.host he]) ++ post.take k := by
        have := tk (l ++ [CallsEv.host he]) post k
        simpa using this
      rw [h1]; simp only [toHostLog_append, hthl]
    have hostPlain : ∀ k, toHostLog ((l ++ post).take (l.length + k)) =
        toHostLog l ++ toHostLog (post.take k) := by
      intro k
      rw [tk, toHostLog_append]
    constructor
    · intro h i x hi cs' reads
      by_cases hlt : i < l.length
      · have hi' : ((l ++ [.host he]) ++ post)[i]? = some x := by
          rw [List.append_assoc, List.getElem?_append_left hlt]
          rwa [List.getElem?_append_left hlt] at hi
        have ht1 : ((l ++ [CallsEv.host he]) ++ post).take i = l.take i := by
          rw [List.append_assoc, List.take_append_of_le_length (Nat.le_of_lt hlt)]
        have ht2 : (l ++ post).take i = l.take i := List.take_append_of_le_length (Nat.le_of_lt hlt)
        rw [ht2] at reads ⊢
        have := h i x hi' cs' (by rwa [ht1])
        rwa [ht1] at this
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hlt)
        have hi' : ((l ++ [.host he]) ++ post)[l.length + 1 + k]? = some x := by
          rw [List.append_assoc, List.getElem?_append_right (by omega),
            List.getElem?_append_right (by simp; omega)]
          rw [List.getElem?_append_right (by omega)] at hi
          simpa [show l.length + 1 + k - l.length - 1 = k by omega,
            show l.length + k - l.length = k by omega] using hi
        rw [hostPlain] at reads ⊢
        have reads' := hostReads_insert (toHostLog (post.take k)) cs' reads (postTake k)
        have := h (l.length + 1 + k) x hi' cs' (by rw [hostIns]; exact reads')
        rw [hostIns] at this
        exact (sizeRefusalOk_congr (lowers cs' k)).mp this
    · intro h i x hi cs' reads
      by_cases hlt : i < l.length
      · have hi' : (l ++ post)[i]? = some x := by
          rw [List.getElem?_append_left hlt]
          rwa [List.append_assoc, List.getElem?_append_left hlt] at hi
        have ht1 : ((l ++ [CallsEv.host he]) ++ post).take i = l.take i := by
          rw [List.append_assoc, List.take_append_of_le_length (Nat.le_of_lt hlt)]
        have ht2 : (l ++ post).take i = l.take i := List.take_append_of_le_length (Nat.le_of_lt hlt)
        rw [ht1] at reads ⊢
        have := h i x hi' cs' (by rwa [ht2])
        rwa [ht2] at this
      · by_cases heq : i = l.length
        · subst heq
          have : x = .host he := by
            rw [List.append_assoc, List.getElem?_append_right (Nat.le_refl _)] at hi
            simpa using hi.symm
          subst this
          trivial
        · obtain ⟨k, rfl⟩ : ∃ k, i = l.length + 1 + k := ⟨i - l.length - 1, by omega⟩
          have hi' : (l ++ post)[l.length + k]? = some x := by
            rw [List.getElem?_append_right (by omega)]
            rw [List.append_assoc, List.getElem?_append_right (by omega),
              List.getElem?_append_right (by simp; omega)] at hi
            simpa [show l.length + 1 + k - l.length - 1 = k by omega,
              show l.length + k - l.length = k by omega] using hi
          rw [hostIns] at reads ⊢
          have reads' := hostReads_drop (toHostLog (post.take k)) cs' reads
          have := h (l.length + k) x hi' cs' (by rw [hostPlain]; exact reads')
          rw [hostPlain] at this
          exact (sizeRefusalOk_congr (lowers cs' k)).mpr this
  have hrec_back : r.Recoverable (l ++ [.host he]) (r.latest (l ++ [.host he])) → r.Recoverable l (r.latest l) := by
    rintro ⟨tail, hown, hfrom, ⟨cs_t, hreads_t, hack_t, hfin_t⟩, hf2, hf3, hf4⟩
    rw [toHostLog_append, hthl] at hreads_t hack_t hfin_t
    simp only [hostStaleOffer_insert_non_conn cs_t _ _ he hnc,
      hostHandedOff_insert_non_conn _ _ cs_t he hnc hrows.handOffs_complete] at hfin_t
    have postTime : ∀ b ∈ toHostLog tail, ∀ tb, b.time = some tb → t ≤ tb := by
      intro b member tb time
      obtain ⟨ce, ownEvent, eventTime⟩ := mem_toHostLog_of_own_time hown member time
      simpa only [hlat_eq] using hfrom ce ownEvent tb eventTime
    have hreads_drop := hostReads_drop (toHostLog tail) cs_t hreads_t
    have hdef_back : ∀ nm rx, AckDeferredBelow ((l ++ [.host he]) ++ tail) nm rx → AckDeferredBelow (l ++ tail) nm rx := by
      rintro nm rx ⟨td, hmem, h1, h2⟩
      rw [List.mem_append, List.mem_append, List.mem_singleton] at hmem
      rcases hmem with (hl | heq) | ht
      · exact ⟨td, List.mem_append_left _ hl, h1, h2⟩
      · cases heq
      · exact ⟨td, List.mem_append_right _ ht, h1, h2⟩
    refine ⟨tail, hown, fun e he' ta hta => Nat.le_trans (by rw [hlat_eq]; exact hle_lat) (hfrom e he' ta hta),
      ⟨cs_t, by rw [toHostLog_append]; exact hreads_drop, ?_, ?_⟩, ?_, ?_, ?_⟩
    · intro nm hnm c hc i j rx hij hi hna hj
      rw [toHostLog_append] at hnm
      rw [← names_insert_non_conn _ _ he hnc] at hnm
      rcases hack_t nm hnm c hc i j rx hij hi hna hj with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (hdef_back nm rx h2)
    · intro nm hnm
      rw [toHostLog_append] at hnm
      rw [← names_insert_non_conn _ _ he hnc] at hnm
      simp only [toHostLog_append]
      refine incLive_mono (fun c hc => ?_) _ (hfin_t nm hnm)
      obtain ⟨net, hnet, het, hack, how, hpa, hfa, htw, hnp, hcl, hab, hre, hao⟩ := hc
      refine ⟨net, hnet, het, fun i j rx hij hi hna hj => ?_, how, hpa, fun i rx hi hna => ?_, htw, hnp, hcl, hab, hre, hao⟩
      · rcases hack i j rx hij hi hna hj with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (hdef_back nm rx h2)
      · rcases hfa i rx hi hna with ⟨k, tx, hik, hk, hcond, hacks⟩ | ⟨k, e, hik, hk, hcond, hend⟩
        · exact Or.inl ⟨k, tx, hik, hk, hcond.imp id (hdef_back nm rx), hacks⟩
        · exact Or.inr ⟨k, e, hik, hk, hcond.imp id (hdef_back nm rx), hend⟩
    · unfold owedState at hf2 ⊢
      rw [List.append_assoc, owedFrom_append] at hf2
      rw [owedFrom_append]
      cases hoq : owedFrom OwedState.empty l with
      | none => rw [hoq] at hf2; cases hf2
      | some st =>
        rw [hoq] at hf2
        simp only [Option.bind_some, List.singleton_append, owedFrom, HostCalls.owedStep, hnorep] at hf2
        exact hf2
    · unfold pendingReports at hf3 ⊢
      rw [List.append_assoc, pendingReportsFrom_append] at hf3
      rw [pendingReportsFrom_append]
      cases hpr : pendingReportsFrom [] l with
      | none => rw [hpr] at hf3; cases hf3
      | some prs =>
        rw [hpr] at hf3
        simp only [Option.bind_some, List.singleton_append, pendingReportsFrom, HostCalls.reportsStep] at hf3
        exact hf3
    · obtain ⟨times, unmatched, throttle, path⟩ := hf4
      refine ⟨?_, (icmpInsert tail postTime).mp unmatched, (throttleInsert tail postTime).mp throttle,
        (pathInsert tail postTime).mp path⟩
      unfold NonDecreasing at times ⊢
      rw [List.pairwise_append] at times
      rw [List.pairwise_append]
      exact ⟨hRel.clock_inv.non_decreasing, times.2.1,
        fun a ha b hb ta tb hta htb => times.2.2 a (List.mem_append_left _ ha) b hb ta tb hta htb⟩
  have hAllow' : r.Allowed (l ++ [.host he]) := by
    obtain ⟨_, hq_some, hpr_some, _, unmatched, throttle, path⟩ := hRel.kept.allowed
    refine ⟨⟨cs, hreads'⟩, ?_, ?_, hnd', icmpAppend unmatched, ?_, ?_⟩
    · rw [howed_eq]; exact hq_some
    · rw [hrep_eq]; exact hpr_some
    · have safe := (throttleInsert [] (by simp [toHostLog])).mpr
          (by simpa only [List.append_nil] using throttle)
      simpa only [List.append_nil] using safe
    · have safe := (pathInsert [] (by simp [toHostLog])).mpr
          (by simpa only [List.append_nil] using path)
      simpa only [List.append_nil] using safe
  have hKept' : Kept r tcpReading (l ++ [.host he]) (h ++ xs) := by
    have kb : l.flatMap CallsEv.below = tookBelow tcpReading [] h := hRel.kept.below
    have ka : l.flatMap CallsEv.above = tookAbove tcpReading [] h := hRel.kept.above
    refine ⟨hAllow', ?_, ?_, ?_, ?_⟩
    · show (l ++ [CallsEv.host he]).flatMap CallsEv.below = tookBelow tcpReading [] (h ++ xs)
      rw [List.flatMap_append, kb, tookBelow_append, List.nil_append]
      simpa using hbelow
    · show (l ++ [CallsEv.host he]).flatMap CallsEv.above = tookAbove tcpReading [] (h ++ xs)
      rw [List.flatMap_append, ka, tookAbove_append, List.nil_append]
      simpa using habove
    · show List.Forall₂ tcpReading.up (ups (h ++ xs)) ((l ++ [CallsEv.host he]).flatMap CallsEv.up)
      rw [ups_append, List.flatMap_append]
      exact forall₂_append hRel.kept.up (by simpa using hup)
    · show List.Forall₂ tcpReading.down (downs (h ++ xs)) ((l ++ [CallsEv.host he]).flatMap CallsEv.down)
      rw [downs_append, List.flatMap_append]
      exact forall₂_append hRel.kept.down (by simpa using hdown)
  let s' : Tcp M Bf Rn Rw Ow := { s with clock := eff }
  have hrow_match_mp : ∀ nm row inc,
      RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm row inc →
      RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) (l ++ [.host he]) nm row inc := fun nm row inc hrm =>
    { hrm with
      in_names := by rw [hnames]; exact hrm.in_names
      listen_sync := fun hs => by
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hrm.listen_sync hs
        refine ⟨h1, h2, h3, ?_, h5, ?_⟩
        · rw [hthl, awaitsAt_snoc_non_conn nm (toHostLog l) he hnc]
          exact h4
        · rw [hthl, subLog_snoc_non_conn nm (toHostLog l) he hnc]
          exact h6
      passive_binding_sync := by rw [hthl, awaitsAt_snoc_non_conn nm (toHostLog l) he hnc]; exact hrm.passive_binding_sync
      syn_recv_listen_carried := fun h1 h2 => by
        rw [hthl, awaitsAt_snoc_non_conn nm (toHostLog l) he hnc]
        exact hrm.syn_recv_listen_carried h1 h2 }
  have hrow_match_mpr : ∀ nm row inc,
      RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) (l ++ [.host he]) nm row inc →
      RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm row inc := fun nm row inc hrm =>
    { hrm with
      in_names := by rw [← hnames]; exact hrm.in_names
      listen_sync := fun hs => by
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hrm.listen_sync hs
        refine ⟨h1, h2, h3, ?_, h5, ?_⟩
        · rw [hthl, awaitsAt_snoc_non_conn nm (toHostLog l) he hnc] at h4
          exact h4
        · rw [hthl, subLog_snoc_non_conn nm (toHostLog l) he hnc] at h6
          exact h6
      passive_binding_sync := by have h' := hrm.passive_binding_sync; rw [hthl, awaitsAt_snoc_non_conn nm (toHostLog l) he hnc] at h'; exact h'
      syn_recv_listen_carried := fun h1 h2 => by
        have h := hrm.syn_recv_listen_carried h1 h2
        rw [hthl, awaitsAt_snoc_non_conn nm (toHostLog l) he hnc] at h
        exact h }
  have hact_mp : ∀ i row inc, ActiveRowInc deviceMtu mem laws s' cs (l ++ [.host he]) i row inc →
      ActiveRowInc deviceMtu mem laws s cs l i row inc := by
    rintro i row inc ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, h3, hrow_match_mpr _ _ _ h4⟩
  have hown_mpr : ∀ nm inc, ActiveRowOwns deviceMtu mem laws s l nm inc →
      ActiveRowOwns deviceMtu mem laws s' (l ++ [.host he]) nm inc := by
    rintro nm inc ⟨i, row, h1, h2, h3, h4⟩
    exact ⟨i, row, h1, h2, h3, hrow_match_mp _ _ _ h4⟩
  have hwit : RowsInv mem laws config key cookieKey deviceMtu s' cs (l ++ [.host he]) ∧
      NotBeforeInv deviceMtu mem laws s' cs (l ++ [.host he]) ∧ DueInv deviceMtu mem laws s' cs (l ++ [.host he]) := by
    refine ⟨?_, ?_, ?_⟩
    · exact
        TcpLayerTopFrameRows.rowsInv_same_slots hrows rfl (fun _ _ h => h)
          (fun nm h => by rwa [hnames] at h) hrow_match_mp hact_mp hown_mpr
          (fun _ _ _ _ _ hack hrec =>
            let ⟨h1, h2⟩ := hack (hrec_back hrec)
            ⟨ackDeadlinesOkCalls_mono (fun e he' => List.mem_append_left _ he') h1,
              finishedAckOkCalls_mono (fun e he' => List.mem_append_left _ he') h2⟩)
          (suffix := [he]) (appended := hthl)
          (noHandoff := fun n x _ present => (hnc n x (List.mem_singleton.mp present).symm).elim)
    · exact
        { rto_floor := fun i row inc ha => hnb.rto_floor i row inc (hact_mp i row inc ha)
          persist_floor := fun i row inc ha => hnb.persist_floor i row inc (hact_mp i row inc ha)
          persist_at_una := fun i row inc ha =>
            (hnb.persist_at_una i row inc (hact_mp i row inc ha)).clock_mono hclk_le
          time_wait_exact := fun i row inc ha => hnb.time_wait_exact i row inc (hact_mp i row inc ha)
          time_wait_only := hnb.time_wait_only
          user_timeout_valid := hnb.user_timeout_valid
          idle_positive_and_eligible := hnb.idle_positive_and_eligible
          idle_deadlines_exact := hnb.idle_deadlines_exact
          rtt_min_floor := hnb.rtt_min_floor
          timers_wake_eq := hnb.timers_wake_eq }
    · exact
        { owed_conn_replies := fun i row inc ha hne =>
            owedHeld_mono (hdue.owed_conn_replies i row inc (hact_mp i row inc ha) hne) hclk_le
          active_open_syn_due := fun i row inc ha hss hnx =>
            (hdue.active_open_syn_due i row inc (hact_mp i row inc ha) hss hnx).imp id (fun h2 => ⟨h2.1, h2.2.imp id (fun h3 => by dsimp only [s']; omega)⟩)
          ack_deadline_armed := fun i row inc idx rx ha hidx hna hno => by
            obtain ⟨h1, h2, h3, hdisj⟩ := hdue.ack_deadline_armed i row inc idx rx (hact_mp i row inc ha) hidx hna hno
            refine ⟨h1, h2, h3, ?_⟩
            rcases hdisj with ha1 | ⟨ha2a, ha2b, hdef⟩ | ha3
            · exact Or.inl ha1
            · exact Or.inr (Or.inl ⟨ha2a, ha2b, hdef.elim
                (fun d => Or.inl (ackDeferredBelow_mono (fun e he' => List.mem_append_left _ he') d))
                (fun hle => Or.inr (Nat.le_trans hle hclk_le))⟩)
            · exact Or.inr (Or.inr ha3)
          unacked_rto_armed := fun i row inc t0 ha heo => by
            obtain ⟨hlt, hdisj⟩ := hdue.unacked_rto_armed i row inc t0 (hact_mp i row inc ha) heo
            refine ⟨hlt, ?_⟩
            rcases hdisj with h1 | h2 | h3
            · exact Or.inl h1
            · exact Or.inr (Or.inl h2)
            · exact Or.inr (Or.inr (h3.of_frame (le_refl _) id hclk_le))
          unacked_retransmit_armed := fun i row inc ha hlt => by
            rcases hdue.unacked_retransmit_armed i row inc (hact_mp i row inc ha) hlt with h1 | h2 | h3
            · exact Or.inl h1
            · exact Or.inr (Or.inl (h2.of_frame (le_refl _) id hclk_le))
            · exact Or.inr (Or.inr h3)
          zwp_armed := fun i row inc b ha hpw hlen => by
            obtain ⟨h1, h2⟩ := hdue.zwp_armed i row inc b (hact_mp i row inc ha) hpw hlen
            refine ⟨fun heq => ?_, fun hlt => ?_⟩
            · rcases h1 heq with a1 | a2 | hrt_zwp | a3
              · exact Or.inl a1
              · exact Or.inr (Or.inl a2)
              · exact Or.inr (Or.inr (Or.inl hrt_zwp))
              · exact Or.inr (Or.inr (Or.inr (a3.of_frame (le_refl _) id hclk_le)))
            · rcases h2 hlt with a1 | a2 | a3
              · exact Or.inl a1
              · exact Or.inr (Or.inl a2)
              · exact Or.inr (Or.inr (a3.of_frame (le_refl _) id hclk_le))
          fin_queued_ready := fun i row inc ha => hdue.fin_queued_ready i row inc (hact_mp i row inc ha)
          fin_queued_progress := fun i row inc ha hfq =>
            (hdue.fin_queued_progress i row inc (hact_mp i row inc ha) hfq).imp id
              (fun h1 => h1.imp id (fun h2 => h2.imp id (fun hle => by dsimp only [s']; omega)))
          unsent_progress := fun i row inc ha hft hns hlen heq =>
            (hdue.unsent_progress i row inc (hact_mp i row inc ha) hft hns hlen heq).imp id
              (fun h1 => h1.imp id (fun hle => by dsimp only [s']; omega))
          pending_reset_tracked := hdue.pending_reset_tracked
          pending_report_pullable := fun i row inc ha => hdue.pending_report_pullable i row inc (hact_mp i row inc ha) }
  have hRel' : TcpTopRel mem laws config key cookieKey deviceMtu s' (l ++ [.host he]) (h ++ xs) := by
    refine
      { kept := hKept'
        no_wire_close := by
          rw [hthl]
          exact hRel.no_wire_close.append (NoWireClose.nonConn hnc)
        no_rtt_cleared := by
          rw [hthl]
          exact hRel.no_rtt_cleared.append (NoRttClearLog.nonConn hnc)
        open_first := by
          rw [hthl]
          exact hRel.open_first.append (NoActiveOpen.nonConn hnc)
        clock_inv := by
          refine hRel.clock_inv.frame [.log, .clock] ?_ ?_
          · clock_same
          · clock_rest
            case clock_lt_far => show eff.val < seq.FAR.val; rw [heff]; exact hRel.clock_inv.max_call_lt_far now
            case non_decreasing => exact hnd'
            case clock_eq => exact hclk_eq
            case host_time_le =>
              intro e he' ta hta
              rw [hthl, List.mem_append, List.mem_singleton] at he'
              rcases he' with hmem | rfl
              · exact Nat.le_trans (hRel.clock_inv.host_time_le e hmem ta hta) hclk_le
              · rw [htime] at hta; cases hta
                have ht_le_eff : t ≤ eff.val := by rw [hclk_eq, hlat_eq]
                exact ht_le_eff
        host_queue :=
          { owed_match := by rw [HostOwedMatch, howed_eq]; exact hRel.host_queue.owed_match
            deferred_rows_sync := hRel.host_queue.deferred_rows_sync
            deferred_row_logged := fun i row hslot hne hcm =>
              List.mem_append_left _ (hRel.host_queue.deferred_row_logged i row hslot hne hcm)
            deferred_tw_live := fun i row hslot hne hcm =>
              (hRel.host_queue.deferred_tw_live i row hslot hne hcm)
            deferred_owed_imp := hRel.host_queue.deferred_owed_imp
            deferred_mask_bits := hRel.host_queue.deferred_mask_bits
            deferred_at_far := hRel.host_queue.deferred_at_far
            reports_owed_sound := hRel.host_queue.reports_owed_sound
            advice_owed_sound := hRel.host_queue.advice_owed_sound
            pending_reports_match := by rw [hrep_eq]; exact hRel.host_queue.pending_reports_match }
        witness := ⟨cs, hreads', hwit.1, hwit.2.1, hwit.2.2⟩ }
  have hAt : r.At t [.host he] := by
    intro e he' t' ht'
    rw [List.mem_singleton] at he'; subst he'
    change (CallsEv.host he).time = some t' at ht'
    simp only [CallsEv.time] at ht'
    rw [htime] at ht'
    exact (Option.some.inj ht').symm
  have hOT : OnTime r l [.host he] t t := by
    intro ⟨tail, hown, hfrom, hf1, hf2, hf3, hf4⟩
    have postTime : ∀ b ∈ toHostLog tail, ∀ tb, b.time = some tb → t ≤ tb := by
      intro b hb tb htb
      obtain ⟨ce, hce, htce⟩ := mem_toHostLog_of_own_time hown hb htb
      exact hfrom ce hce tb htce
    refine ⟨tail, hown, hfrom, ?_, ?_, ?_, ?_⟩
    · obtain ⟨cs_t, hreads_t, hack_t, hfin_t⟩ := hf1
      rw [toHostLog_append] at hreads_t hack_t hfin_t
      have hreads_ins := hostReads_insert (toHostLog tail) cs_t hreads_t postTime
      have hsub : ∀ e, e ∈ l ++ tail → e ∈ (l ++ [.host he]) ++ tail := fun e he' => by
        rcases List.mem_append.mp he' with h1 | h2
        · exact List.mem_append_left _ (List.mem_append_left _ h1)
        · exact List.mem_append_right _ h2
      rw [toHostLog_append, hthl]
      refine ⟨cs_t, hreads_ins, ?_, ?_⟩
      · intro nm hnm c hc
        rw [names_insert_non_conn _ _ he hnc] at hnm
        exact ackDeadlinesOkCalls_mono hsub (hack_t nm hnm c hc)
      · intro nm hnm
        rw [names_insert_non_conn _ _ he hnc] at hnm
        simp only [hostStaleOffer_insert_non_conn cs_t _ _ he hnc,
          hostHandedOff_insert_non_conn _ _ cs_t he hnc hrows.handOffs_complete]
        exact incLive_mono (fun c => incFinishedCalls_mono hsub) _ (hfin_t nm hnm)
    · unfold owedState at hf2 ⊢
      rw [List.append_assoc, owedFrom_append]
      rw [owedFrom_append] at hf2
      cases hoq : owedFrom OwedState.empty l with
      | none => rw [hoq] at hf2; cases hf2
      | some st =>
        rw [hoq] at hf2
        simp only [Option.bind_some] at hf2 ⊢
        rw [List.singleton_append, owedFrom, HostCalls.owedStep, hnorep]
        exact hf2
    · unfold pendingReports at hf3 ⊢
      rw [List.append_assoc, pendingReportsFrom_append]
      rw [pendingReportsFrom_append] at hf3
      cases hpr : pendingReportsFrom [] l with
      | none => rw [hpr] at hf3; cases hf3
      | some prs =>
        rw [hpr] at hf3
        simp only [Option.bind_some] at hf3 ⊢
        simp only [List.singleton_append, pendingReportsFrom, HostCalls.reportsStep, Option.bind_some]
        exact hf3
    · obtain ⟨times, unmatched, throttle, path⟩ := hf4
      refine ⟨?_, (icmpInsert tail postTime).mpr unmatched, (throttleInsert tail postTime).mpr throttle,
        (pathInsert tail postTime).mpr path⟩
      unfold NonDecreasing at times ⊢
      rw [List.pairwise_append] at times
      rw [List.pairwise_append]
      refine ⟨hnd', times.2.1, fun a ha b hb ta tb hta htb => ?_⟩
      rcases List.mem_append.mp ha with ha' | ha'
      · exact times.2.2 a ha' b hb ta tb hta htb
      · rw [List.mem_singleton] at ha'; subst ha'
        simp only [CallsEv.time] at hta
        rw [htime] at hta; cases hta
        exact hfrom b hb tb htb
  exact ⟨hRel', hAt, hOT, hreads', hwit⟩

end TcpLayerTopHandshakeHostSpecs
