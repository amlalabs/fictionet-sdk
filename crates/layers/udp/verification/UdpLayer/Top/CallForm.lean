import UdpLayer.Effect.Refused
import UdpLayer.Top.ResolutionArrive
import UdpLayer.Top.ResolutionBind
import UdpLayer.Top.ResolutionSend
import UdpLayer.Top.ResolutionEmit
import UdpLayer.Top.ResolutionPrepare
import UdpLayer.Top.ResolutionPull
import UdpLayer.Top.ResolutionProgress
import UdpLayer.Inv.CallRel
import UdpLayer.Lemmas.Bridge
import UdpLayer.Step.Arrive
import UdpLayer.Step.Bind
import UdpLayer.Step.Boot
import UdpLayer.Step.Close
import UdpLayer.Step.Deferred
import UdpLayer.Step.Emit
import UdpLayer.Step.New
import UdpLayer.Step.Prepare
import UdpLayer.Step.Pull
import UdpLayer.Step.Query
import UdpLayer.Step.Receive
import UdpLayer.Step.Recoverable
import UdpLayer.Step.Send
import UdpLayer.Step.Unsent
import UdpLayer.Step.Wake
import UdpLayer.Lemmas.Rfc.Notation
import UdpLayer.Lemmas.Rfc.SendQueue
import LayerDeferred
import UdpLayer.Lemmas.NoHangs.Measure

/-! # The UDP layer in the call form

The top theorem of `crates/layers/udp` (`udp_meets_rfc`): the translated UDP layer
(`FictionetLayerUdp`) meets `rfc/udp` (`Udp.Host.formWithResolution`) in the call form
(`Machines.Calls.MeetsRfc`), from any state built by the translated constructor
`Udp.new`, for every lawful storage instance (`Machines.Storage.SliceLawful`,
`Machines.Storage.RowsLawful`), with an API admitting every call
(`admits := fun _ _ => True`), the shared reading `Udp.Host.udpResolutionReading`,
and `backUp := fun _ _ => True` (any upper-layer refusal of an asynchronous
upcall is handled by `Takes.refused`).

* `pads_nothing`: UDP's header answers no least length beyond its own, in
  every state (`Calls.PadsNothing`), which the joins need of every layer
  above the link. UDP takes no unit from above through the trait (its
  request is core's `NoUnit`, which has no value), so it never answers a
  header at all.
* `udp_meets_rfc`: `Machines.Calls.MeetsRfc` against `Udp.Host.form` with
  bound `Udp.maxLength`, passing both `#rfc_acceptance` and `#stack_shape`
  (Checks B and C). -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc UdpLayerSim UdpQueue
open Machines Machines.Calls

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace UdpLayerTop

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

/-- UDP pads nothing behind it: no request reaches its `header`. -/
theorem pads_nothing
    (Pr : Udp X M P R AD → Prop) :
    PadsNothing
      (Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple
        mem) Pr :=
  fun _ _ rq _ _ _ => nomatch rq

#print axioms pads_nothing

/-- The concrete call relation retained for composition with IP. -/
theorem udp_meets_rfc_with_relation
    (hM : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hP : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      mem.coreconvertAsMutSelf_PayloadSliceU8Inst)
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (config : memory.Config) (host : memory.HostConfig) (arenas : memory.Arenas X M P R AD)
    (s₀ : Udp X M P R AD)
    (start : Udp.new mem config host arenas = ok (some s₀)) :
    let v4 := Udp.Host.readOr ((fun a => a.val) <$> mem.AddressListInst.ipv4 arenas.addresses) []
    let v6 := Udp.Host.readOr ((fun a => a.val) <$> mem.AddressListInst.ipv6 arenas.addresses) []
    let s4 := Udp.Host.readOr (source4_of mem.AddressListInst host.source4 arenas.addresses) host.source4
    ∃ (c : Cfg) (n : Usize) (facts : Udp.Host.Facts),
      facts = Udp.Host.udpLayerFacts s4 host.source6 v4 v6 host.size4_max host.size6_max
        config.payload_bytes host.ephemeral_key
        (Udp.Host.udpSlotCount mem.fictionet_corelayerRowsSelf_RowsSocketInst arenas.rows)
        ephemeral_draw ∧
      facts.sendFacts = sendFactsOf c ∧
      c.slotCount = Udp.Host.udpSlotCount mem.fictionet_corelayerRowsSelf_RowsSocketInst arenas.rows ∧
      (∃ q tagged, StableCallRel mem c facts n s₀ [] [] q tagged) ∧
      MeetsRfc
        (Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple
          mem)
        ({ call := fun s now qy => do
             let (x, s', out') ← Udp.call mem s now qy.1 qy.2
             ok ((x, out'), s')
           admits := fun _ _ => True } :
          Api (Udp X M P R AD)
            (fictionet_interface_datagrams_with_ports.ToUdp Usize (Slice U8) × Slice U8)
            (Option (fictionet_interface_datagrams_with_ports.FromUdp Usize Usize
              fictionet_interface_datagrams.IcmpMessage) × Slice U8))
        (Udp.Host.formWithResolution fictionet_interface_datagrams.IcmpMessage facts)
        Udp.Host.udpResolutionReading
        Udp.maxLength
        Udp.Host.udpBack
        (fun _ _ => True)
        (fun s l h => ∃ q tagged, StableCallRel mem c facts n s l h q tagged)
        (arrivalEvidence := some Udp.Host.udpArrivalEvidence) := by
  have captured := new_configures_bootstrap mem config host arenas s₀ start
  rcases mem with mem
  set b := s₀.bootstrap.mode
  have hb : mem.BOOTSTRAP = ok b := captured
  intro v4 v6 s4
  have hM' : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst :=
    Lawful.of_chain hM
  have hP' : Lawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst :=
    Lawful.of_chain hP
  obtain ⟨hagree, hwrite, hpast, hnone⟩ := hRows
  have hRows' : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst :=
    { law := RowsLaw.of_chain _ ⟨hagree, hwrite⟩, past := hpast, none_back := hnone }
  obtain ⟨n, hcfg, hsim0, hreads, cleared⟩ := new_sim mem hRows' config host arenas s₀ hb start
  set ad : UdpEffect.AddressLists :=
    { v4 := Udp.Host.readOr (mem.AddressListInst.ipv4 arenas.addresses) (Slice.new U32),
      v6 := Udp.Host.readOr (mem.AddressListInst.ipv6 arenas.addresses) (Slice.new U128),
      any_ip := Udp.Host.readOr (mem.AddressListInst.any_ip arenas.addresses) false } with haddef
  have hv4eq : v4 = ad.v4.val := by
    show Udp.Host.readOr ((fun a => a.val) <$> mem.AddressListInst.ipv4 arenas.addresses) [] = _
    rw [hreads.ipv4]
    exact Udp.Host.readOr_ok _ (by
      rw [show (ok ad.v4 : Result _) = pure ad.v4 from rfl, map_pure]; rfl)
  have hv6eq : v6 = ad.v6.val := by
    show Udp.Host.readOr ((fun a => a.val) <$> mem.AddressListInst.ipv6 arenas.addresses) [] = _
    rw [hreads.ipv6]
    exact Udp.Host.readOr_ok _ (by
      rw [show (ok ad.v6 : Result _) = pure ad.v6 from rfl, map_pure]; rfl)
  rw [hv4eq, hv6eq]
  set c : Cfg :=
    { s4 := s4, s6 := host.source6, z4 := host.size4_max, z6 := host.size6_max,
      cap := config.payload_bytes.val, ephemeralKey := host.ephemeral_key,
      slotCount := Udp.Host.udpSlotCount mem.fictionet_corelayerRowsSelf_RowsSocketInst arenas.rows,
      addrs := ad, boot := b }
    with hcdef
  set facts : Udp.Host.Facts :=
    Udp.Host.udpLayerFacts s4 host.source6 ad.v4.val ad.v6.val
      host.size4_max host.size6_max
      config.payload_bytes host.ephemeral_key (Udp.Host.udpSlotCount mem.fictionet_corelayerRowsSelf_RowsSocketInst arenas.rows)
      ephemeral_draw with hfactsdef
  have hlf := udpLayerFacts_eq mem.fictionet_corelayerRowsSelf_RowsSocketInst config host arenas s4 ad b
    (new_any_ip_off mem config host arenas s₀ start)
  have hf_set := hlf.settings
  have hf_sbuf := hlf.send_buffer
  have hf_mopt := hlf.max_send_options
  have hf_maxp := hlf.max_ports
  have hf_hosts := hlf.host_addresses
  have hf_tp := hlf.send_tunnel_ports
  have hf_frag := hlf.local_fragmentation
  have hf_send := hlf.send_facts
  have hf_view := hlf.host
  have hf_ef := hlf.ephemeral
  have hf_draw := hlf.ephemeral_draw
  have hcoh : facts.Coherent :=
    factsCoherent_of_cfg hcfg facts hf_set hf_sbuf hf_mopt hf_hosts hf_tp hf_frag
      hf_send hf_view (by rw [hf_ef]; exact ephemeralFacts_permitted)
      (fun k ports req => by rw [hf_ef, hf_draw]; exact ephemeralDrawOf_valid c.ephemeralKey k ports req)
  refine ⟨c,n,facts,rfl,hf_send,rfl,?_,?_⟩
  · exact ⟨_, [], ResolutionCallRel.initial mem hcoh hsim0 cleared,
      fun _ _ none => by cases none⟩
  · refine
      { kept := fun ⟨_, _, r, _⟩ => r.kept
        arrive := ?_
        call := ?_
        pull := ?_
        header := fun rq _ => nomatch rq
        want := fun _ rq _ => nomatch rq
        prepare := ?_
        unblocked := fun ⟨q, tags, r, stable⟩ => by
          obtain ⟨s', run, kept⟩ := r.unblocked hRows'
          exact ⟨s', run, q, tags, kept, stable⟩
        wake := ?_
        progress := ?_ }
    · intro s l h now b ⟨q, tags, rel, stable⟩ received
      obtain ⟨a, next, after, es, native, notHeld, hands, related, sound⟩ :=
        rel.arrive hM' hP' hRows' hcfg hf_set hf_hosts hf_tp now b received
      refine ⟨a, next, native, hands, Or.inl ⟨es, fun _ => ⟨after, tags, related, sound stable⟩,
        (fun _ _ _ ht => nomatch ht),
        (fun _ => related.recoverable hRows' hf_send _),
        (fun hH => (notHeld hH).elim),
        fun x _ why _ => ?_⟩⟩
      exact ⟨next, [.ordinary .upperRefusal], UdpEffect.refused_eq mem next now why, ⟨after, tags, related.upper_refusal hRows' why, sound stable⟩,
        (fun _ _ _ ht => nomatch ht),
        (fun _ => (related.upper_refusal hRows' why).recoverable hRows' hf_send _)⟩
    · intro s l h now command _ ⟨q, tags, rel, stable⟩
      rcases command with ⟨cmd, out⟩
      have called : ∃ x next out' after es tagged',
          Udp.call mem s now cmd out = ok (x, next, out') ∧
          StableCallRel mem c facts n next (l ++ es)
            (h ++ [.above (.call (cmd, out)), .up (.answer (x, out'))]) after tagged' := by
        cases cmd with
        | Bind req =>
          obtain ⟨x, next, after, es, run, kept, sound⟩ :=
            rel.bind hM' hRows' hcfg hf_hosts hf_ef hf_draw hf_maxp now req out
          exact ⟨x, next, out, after, es, tags, run, kept, sound stable⟩
        | Close handle =>
          obtain ⟨x, next, after, es, run, kept, sound⟩ := rel.close hRows' now handle out
          exact ⟨x, next, out, after, es, tags, run, kept, sound stable⟩
        | Send req =>
          obtain ⟨x, next, after, es, tagged', run, kept, sound⟩ :=
            rel.send hM' hP' hRows' hcfg hf_send hf_maxp now req out
          exact ⟨x, next, out, after, es, tagged', run, kept, sound stable⟩
        | Receive handle =>
          obtain ⟨x, next, out', after, es, run, kept, sound⟩ := rel.receive hRows' now handle out
          exact ⟨x, next, out', after, es, tags, run, kept, sound stable⟩
        | Query req =>
          obtain ⟨x, next, after, es, run, kept, sound⟩ := rel.query hRows' hcfg hf_view now req out
          exact ⟨x, next, out, after, es, tags, run, kept, sound stable⟩
        | PermitBootstrap handle =>
          obtain ⟨x, next, after, es, tagged', run, kept, sound⟩ :=
            rel.permit_bootstrap hM' hRows' now handle out
          exact ⟨x, next, out, after, es, tagged', run, kept, sound stable⟩
        | EndBootstrap handle =>
          obtain ⟨x, next, after, es, run, kept, sound⟩ := rel.end_bootstrap hRows' now handle out
          exact ⟨x, next, out, after, es, tags, run, kept, sound stable⟩
      obtain ⟨x, next, out', after, es, tagged', run, kept, sound⟩ := called
      exact ⟨(x, out'), next, es, (by dsimp only; rw [run]; simp only [bind_ok]; rfl), ⟨after, tagged', kept, sound⟩,
        (fun _ _ _ ht => nomatch ht), (fun _ => kept.recoverable hRows' hf_send _)⟩
    · intro s l h now ⟨q, tags, rel, stable⟩
      have readback : ∃ p next es after tagged',
          (Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple
            mem).pull s now = ok (p, next) ∧
          StableCallRel mem c facts n next (l ++ es) (h ++ pulled p) after tagged' := by
        cases slot : s.send_error with
        | some report =>
          obtain ⟨next, es, after, tagged', native, kept, _, noDebt⟩ :=
            rel.pull_pending_ip_refusal hRows' slot now
          refine ⟨_, next, _, after, tagged', native, kept, ?_⟩
          intro empty
          apply noDebt
          cases occupied : next.send_error with
          | none => rfl
          | some reason => rw [kept.sim.errs, occupied] at empty; cases empty
        | none =>
          obtain ⟨p, next, native⟩ := pull_sim mem hM' hRows' rel.sim now facts hf_send
          cases p with
          | Nothing =>
            exact ⟨.Nothing, next, [], q, tags, native.returns,
              by simpa only [List.append_nil, pulled] using
                (rel.pull_nothing hM' hRows' hf_send now native.returns), stable⟩
          | Taken =>
            obtain ⟨_, _, proof⟩ := native.after
            exact (proof.not_taken rfl).elim
          | Up x =>
            have noDebt := stable (by rw [rel.sim.errs, slot])
            obtain ⟨es, after, tagged', kept, sound⟩ :=
              rel.pull_unfit hM' hRows' hf_send now slot noDebt native.returns
            exact ⟨.Up x, next, es, after, tagged', native.returns, kept, sound stable⟩
      obtain ⟨p, next, es, after, tagged', native, kept, sound⟩ := readback
      refine ⟨p, next, es, native, ⟨after, tagged', kept, sound⟩,
        (fun _ _ _ ht => nomatch ht), (fun _ => kept.recoverable hRows' hf_send _),
        fun x up why _ => ?_⟩
      subst p
      have refused := kept.upper_refusal hRows' why
      refine ⟨next, [.ordinary .upperRefusal], UdpEffect.refused_eq mem next now why, ⟨after, tagged', ?_, sound⟩,
        (fun _ _ _ ht => nomatch ht), (fun _ => refused.recoverable hRows' hf_send _)⟩
      simpa only [pulled, List.append_assoc, List.singleton_append] using refused
    · intro s l h now ⟨q, tagged, rel, stable⟩
      obtain ⟨o, next, prepared, kept⟩ := rel.prepare hM' hRows' now
      refine ⟨o, next, [], prepared.prepare, ⟨q, tagged, by simpa only [List.append_nil] using kept, stable⟩,
        (fun _ _ _ ht => nomatch ht), ?_, ?_⟩
      · intro header selected
        obtain ⟨length, ready⟩ := prepared.ready header selected
        have noDebt := stable (by rw [kept.sim.errs, ready.1])
        refine ⟨length, trivial, (fun _ => by simpa only [List.append_nil] using rel.recoverable hRows' hf_send _), ?_, ?_, ?_⟩
        · intro out capacity
          obtain ⟨next, written, after, es, remaining, run, count, committed, sound⟩ :=
            kept.emit hRows' ready noDebt now out capacity hf_send
          exact ⟨next, written, es, run, count,
            ⟨after, remaining, by simpa only [List.append_nil] using committed, sound stable⟩,
            (fun _ _ _ ht => nomatch ht), (fun _ => by simpa only [List.append_nil] using committed.recoverable hRows' hf_send _)⟩
        · intro reason
          obtain ⟨next, after, es, remaining, run, committed, sound⟩ :=
            kept.unsent hRows' ready noDebt now reason hf_send
          exact ⟨next, es, run,
            ⟨after, remaining, by simpa only [List.append_nil] using committed, sound stable⟩,
            (fun _ _ _ ht => nomatch ht), (fun _ => by simpa only [List.append_nil] using committed.recoverable hRows' hf_send _)⟩
        · obtain ⟨next, run, deferred⟩ := kept.deferred hRows' now
          have nextRel : ∃ after remaining,
              StableCallRel mem c facts n next ((l ++ []) ++ [])
                (h ++ [.deferred (callTime now)]) after remaining :=
            ⟨q, tagged, by simpa only [List.append_nil] using deferred, stable⟩
          exact ⟨next, [], run, DeferredThen.plain (fun _ h => h) nextRel,
            (fun _ _ _ ht => nomatch ht), (fun _ => by simpa only [List.append_nil] using deferred.recoverable hRows' hf_send _)⟩
      · intro nothing
        refine ⟨(fun _ => by simpa only [List.append_nil] using rel.recoverable hRows' hf_send _), ?_⟩
        rintro ⟨s', quiet⟩
        refine ⟨(fun _ _ _ due => due), ?_⟩
        intro w read maxWake _
        obtain ⟨_, errors, _⟩ := prepared.idle nothing s' quiet
        obtain ⟨actual, wake⟩ := wake_sim mem hRows' kept.sim
        have readWake := Library.ok_inj (wake.call.symm.trans read)
        have top : w = core.num.U64.MAX := UScalar.eq_of_val_eq (by
          rw [maxWake]; simp [core.num.U64.MAX, U64.max_eq, U64.rMax])
        have empty : q.pending = [] :=
          List.map_eq_nil_iff.mp (kept.agrees.trans (wake.idle.2 (readWake.trans top)))
        exact ⟨q, by simpa only [List.append_nil] using rel.run, empty, errors⟩
    · intro s l h ⟨q, tags, rel, stable⟩
      obtain ⟨w, wake⟩ := wake_sim mem hRows' rel.sim
      exact ⟨w, wake.call, fun _ t missing => (missing (rel.recoverable hRows' hf_send t)).elim⟩
    · -- progress
      classical
      have hburst_eq : ∀ {s q ups}, Sim mem c s q ups n →
          UdpLayerNoHangs.burst mem n s  = q.sending.length :=
        fun hs => UdpLayerNoHangs.burst_eq mem hRows' hs
      refine ⟨fun _ => 0, UdpLayerNoHangs.burst mem n, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · -- pull = .Taken is impossible for UDP
        intro s l h now s' ⟨q, _, rel, _⟩ hpull
        have hsim := rel.sim
        obtain ⟨p, _, hres⟩ :=
          pull_sim mem hM' hRows' hsim now facts hf_send
        have hpull' := hres.returns
        obtain ⟨_, _, hev⟩ := hres.after
        have hne := hev.not_taken
        rw [hpull] at hpull'
        simp only [Result.ok.injEq, Prod.mk.injEq] at hpull'
        exact absurd hpull'.1.symm hne
      · intro _ _ _ _ _ _ _; exact Nat.le_refl 0
      · intro _ _ _ _ _ _ _; exact Nat.le_refl 0
      · -- prepare = none ∧ pull = Nothing ∧ wake ≠ U64.max ⇒ deferred rows unblock at w = U64.max - 1
        intro s l h now s' s'' w ⟨q, _, rel, _⟩ hprep hpull hwake hne hclk
        have hsim := rel.sim
        obtain ⟨o, s1, hres⟩ :=
          prepare_sim mem hM' hRows' hsim now
        have hprep' := hres.prepare
        have hsim1 := hres.sim
        have hnone := hres.idle
        have hprep0 :
            Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
              { mem with } s now = ok (none, s') := hprep
        rw [hprep0] at hprep'
        simp only [Result.ok.injEq, Prod.mk.injEq] at hprep'
        obtain ⟨rfl, rfl⟩ := hprep'
        obtain ⟨hse', -, hall⟩ := hnone rfl s'' hpull
        obtain ⟨w', hwo⟩ := wake_sim mem hRows' hsim1
        have hwake' := hwo.call
        have hiff := hwo.idle
        have hdefw := hwo.deferred
        have hwake0 :
            Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake
              { mem with } s' = ok w := hwake
        rw [hwake0] at hwake'
        simp only [Result.ok.injEq] at hwake'
        subst hwake'
        have hwne : w ≠ core.num.U64.MAX := fun e => by
          apply hne; rw [e]; simp [core.num.U64.MAX, U64.max_eq, U64.rMax]
        have hwd :=
          hdefw (fun i sock hi hsi => (hall i sock hi hsi).imp id (fun h => ⟨h.2.1, h.2.2⟩)) hwne
        have hwval := hwd.at_deferral
        have hsdef_ne := hwd.deferred
        obtain ⟨i0, sock0, hbusy⟩ := hwd.busy
        have hi0 := hbusy.lt
        have hsi0 := hbusy.row
        have htx0 := hbusy.nonempty
        have hdef_eq_now : s'.deferred_at = now := by
          rcases hall i0 sock0 hi0 hsi0 with h0 | ⟨heq, -, -⟩
          · exact absurd h0 htx0
          · exact heq
        have hlatest0 : ∀ xs : List (Udp.Host.ResolutionEvent Msg), (Udp.Host.formWithResolution Msg facts).latest xs = 0 := by
          intro xs
          induction xs with
          | nil => rfl
          | cons _ _ ih => exact ih
        have hclk_eq : (Udp.Host.formWithResolution Msg facts).clock l now = now.val := by
          have h0 := hclk
          unfold Machines.Rfc.clock Machines.callTime at h0 ⊢
          rw [hlatest0 l] at h0 ⊢
          have hm : 2 ≤ U64.max := by simp [U64.max_eq, U64.rMax]
          omega
        have hnow_lt : now.val < w.val := by
          rw [hclk_eq] at hclk
          have hm : 2 ≤ U64.max := by simp [U64.max_eq, U64.rMax]
          omega
        have hw_ne_def : w ≠ s'.deferred_at := by
          rw [hdef_eq_now]
          intro e; rw [e] at hnow_lt; omega
        refine ⟨by rw [hclk_eq]; exact hnow_lt, ?_⟩
        obtain ⟨o'', s3, hres⟩ :=
          prepare_sim mem hM' hRows' hsim1 w
        have hprep3 := hres.prepare
        have hsim3 := hres.sim
        have hclr3 := hres.clears_deferral
        have hnone3 := hres.idle
        have hs3_def : s3.deferred_at = core.num.U64.MAX := hclr3 hse' hsdef_ne hw_ne_def
        refine ⟨o'', s3, hprep3, ?_⟩
        cases o'' with
        | some hd'' => exact Or.inl rfl
        | none =>
          obtain ⟨p3, s4, hres⟩ :=
            pull_sim mem hM' hRows' hsim3 w facts hf_send
          have hpull3 := hres.returns
          obtain ⟨_, _, hev⟩ := hres.after
          have hpne3 := hev.not_taken
          cases p3 with
          | Up x => exact Or.inr (Or.inl ⟨x, s4, hpull3⟩)
          | Taken => exact absurd rfl hpne3
          | Nothing =>
            exfalso
            obtain ⟨-, -, hall3⟩ := hnone3 rfl s4 hpull3
            have hall3_0 : ∀ i sock, i.val < n.val → mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s3.rows i = ok (some sock) →
                sock.tx.len = 0#usize := fun i sock hi hsi => by
              rcases hall3 i sock hi hsi with h0 | ⟨-, hne_max, -⟩
              · exact h0
              · exact absurd hs3_def hne_max
            obtain ⟨w3, hwo3⟩ := wake_sim mem hRows' hsim3
            have hiff3 := hwo3.idle
            have hqnil : q.udp.sending = [] := by
              obtain ⟨g, hg, hgn, hperm⟩ := hsim3.rows
              have hflat : (List.range n.val).flatMap g = [] := by
                rw [List.flatMap_eq_nil_iff]
                intro j hj
                rw [List.mem_range] at hj
                have hjb : j < 2 ^ UScalarTy.Usize.numBits := by have := n.hBounds; scalar_tac
                let ji : Usize := UScalar.ofNatCore j hjb
                have hjv : ji.val = j := UScalar.ofNatCore_val_eq hjb
                obtain ⟨o, _, hrowAt⟩ := hRows'.law.agree s3.rows ji
                have ho := hrowAt.row
                rcases o with _ | sock
                · have := (hgn ji (by omega) ho).1; rwa [hjv] at this
                · have htx0' := hall3_0 ji sock (by omega) ho
                  obtain ⟨es, met, pay, htq⟩ := (hg ji sock (by omega) ho).tx
                  have hv := htq.view
                  have hfa := htq.sends
                  have hes0 : es = [] := List.eq_nil_of_length_eq_zero
                    (by have := hv.len; rw [htx0'] at this; simpa using this.symm)
                  subst hes0
                  rw [List.forall₂_nil_left_iff] at hfa
                  rwa [hjv] at hfa
              rw [hflat] at hperm
              exact List.perm_nil.1 hperm.symm
            exact hwne (hiff.1 hqnil)
      · -- emit strictly decreases burst
        intro s l h now hd s' out s'' out' ⟨q, _, rel, _⟩ hprep hout hemit
        have hsim := rel.sim
        obtain ⟨o, s1, hres⟩ :=
          prepare_sim mem hM' hRows' hsim now
        have hprep' := hres.prepare
        have hsim1 := hres.sim
        have hsome := hres.ready
        have hprep0 :
            Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
              { mem with } s now = ok (some hd, s') := hprep
        rw [hprep0] at hprep'
        simp only [Result.ok.injEq, Prod.mk.injEq] at hprep'
        obtain ⟨rfl, rfl⟩ := hprep'
        obtain ⟨-, hready⟩ := hsome hd rfl
        obtain ⟨s2, out2, hres⟩ :=
          emit_sim mem hRows' hsim1 hready now out hout facts hf_send
        have hemit' := hres.returns
        obtain ⟨_, q2, hev⟩ := hres.after
        have hsim2 := hev.sim
        have hlt := hev.shrinks
        have hemit0 :
            Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit
              { mem with } s' now out = ok (s'', out') := hemit
        rw [hemit0] at hemit'
        simp only [Result.ok.injEq, Prod.mk.injEq] at hemit'
        obtain ⟨rfl, -⟩ := hemit'
        rw [hburst_eq hsim2, hburst_eq hsim]
        exact hlt
      · -- unsent strictly decreases burst
        intro s l h now hd s' f s'' ⟨q, _, rel, _⟩ hprep hunsent
        have hsim := rel.sim
        obtain ⟨o, s1, hres⟩ :=
          prepare_sim mem hM' hRows' hsim now
        have hprep' := hres.prepare
        have hsim1 := hres.sim
        have hsome := hres.ready
        have hprep0 :
            Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
              { mem with } s now = ok (some hd, s') := hprep
        rw [hprep0] at hprep'
        simp only [Result.ok.injEq, Prod.mk.injEq] at hprep'
        obtain ⟨rfl, rfl⟩ := hprep'
        obtain ⟨-, hready⟩ := hsome hd rfl
        obtain ⟨s2, hres⟩ :=
          unsent_sim mem hRows' hsim1 hready now f facts hf_send
        have hunsent' := hres.returns
        obtain ⟨_, q2, hev⟩ := hres.after
        have hsim2 := hev.sim
        have hlt := hev.shrinks
        have hunsent0 :
            Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent
              { mem with } s' now f = ok s'' := hunsent
        rw [hunsent0] at hunsent'
        simp only [Result.ok.injEq] at hunsent'
        subst hunsent'
        rw [hburst_eq hsim2, hburst_eq hsim]
        exact hlt

#print axioms udp_meets_rfc_with_relation

/-- `udp_meets_rfc` with what its relation says of a related state: the
layer's configuration `c`, the rows' count `n` and the RFC spec's `facts`
(their send facts `c`'s, `c`'s slot count the arena's), and each related state
simulating a run state of `rfc/udp` (`Sim`). `udp_no_hangs` reads it. -/
theorem udp_meets_rfc_sim
    (hM : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hP : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      mem.coreconvertAsMutSelf_PayloadSliceU8Inst)
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (config : memory.Config) (host : memory.HostConfig) (arenas : memory.Arenas X M P R AD)
    (s₀ : Udp X M P R AD)
    (start : Udp.new mem config host arenas = ok (some s₀)) :
    let v4 := Udp.Host.readOr ((fun a => a.val) <$> mem.AddressListInst.ipv4 arenas.addresses) []
    let v6 := Udp.Host.readOr ((fun a => a.val) <$> mem.AddressListInst.ipv6 arenas.addresses) []
    let s4 := Udp.Host.readOr (source4_of mem.AddressListInst host.source4 arenas.addresses) host.source4
    ∃ Rel,
      Rel s₀ [] [] ∧
      MeetsRfc
        (Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple
          mem)
        ({ call := fun s now qy => do
             let (x, s', out') ← Udp.call mem s now qy.1 qy.2
             ok ((x, out'), s')
           admits := fun _ _ => True } :
          Api (Udp X M P R AD)
            (fictionet_interface_datagrams_with_ports.ToUdp Usize (Slice U8) × Slice U8)
            (Option (fictionet_interface_datagrams_with_ports.FromUdp Usize Usize
              fictionet_interface_datagrams.IcmpMessage) × Slice U8))
        (Udp.Host.formWithResolution fictionet_interface_datagrams.IcmpMessage
          (Udp.Host.udpLayerFacts s4 host.source6 v4 v6 host.size4_max host.size6_max
            config.payload_bytes host.ephemeral_key
            (Udp.Host.udpSlotCount mem.fictionet_corelayerRowsSelf_RowsSocketInst arenas.rows)
            ephemeral_draw))
        Udp.Host.udpResolutionReading
        Udp.maxLength
        Udp.Host.udpBack
        (fun _ _ => True)
        Rel (arrivalEvidence := some Udp.Host.udpArrivalEvidence) ∧
      ∃ (c : Cfg) (n : Usize) (facts : Udp.Host.Facts),
        facts.sendFacts = sendFactsOf c ∧
        c.slotCount = Udp.Host.udpSlotCount mem.fictionet_corelayerRowsSelf_RowsSocketInst arenas.rows ∧
        ∀ s l h, Rel s l h → ∃ q ups, Sim mem c s q ups n := by
  intro v4 v6 s4
  obtain ⟨c,n,facts,e,send,slots,start',meets⟩ :=
    udp_meets_rfc_with_relation mem hM hP hRows config host arenas s₀ start
  subst facts
  exact ⟨_, start', meets, c, n, _, send, slots, fun _ _ _ ⟨q, _, r, _⟩ => ⟨q.udp, _, r.sim⟩⟩

/-- The translated UDP layer (`FictionetLayerUdp`) meets `rfc/udp`
(`Udp.Host.formWithResolution`) in the call form (`Machines.Calls.MeetsRfc`) from any state
built by `Udp.new`, for every lawful storage instance. The RFC spec's facts
read the host's other addresses from the configured arena, as `Udp::new` reads
them through `AddressList`: the IPv4 and IPv6 lists of any length (`v4`,
`v6`), and the interface's IPv4 source as `Udp::new` takes it (`s4`,
`source4_of`): the configured one, or while that is 0 the first held IPv4
address. See `udp_meets_rfc_sim` for the proof. -/
theorem udp_meets_rfc
    (hM : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hP : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      mem.coreconvertAsMutSelf_PayloadSliceU8Inst)
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (config : memory.Config) (host : memory.HostConfig) (arenas : memory.Arenas X M P R AD)
    (s₀ : Udp X M P R AD)
    (start : Udp.new mem config host arenas = ok (some s₀)) :
    let v4 := Udp.Host.readOr ((fun a => a.val) <$> mem.AddressListInst.ipv4 arenas.addresses) []
    let v6 := Udp.Host.readOr ((fun a => a.val) <$> mem.AddressListInst.ipv6 arenas.addresses) []
    let s4 := Udp.Host.readOr (source4_of mem.AddressListInst host.source4 arenas.addresses) host.source4
    ∃ Rel,
      Rel s₀ [] [] ∧
      MeetsRfc
        (Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple
          mem)
        ({ call := fun s now qy => do
             let (x, s', out') ← Udp.call mem s now qy.1 qy.2
             ok ((x, out'), s')
           admits := fun _ _ => True } :
          Api (Udp X M P R AD)
            (fictionet_interface_datagrams_with_ports.ToUdp Usize (Slice U8) × Slice U8)
            (Option (fictionet_interface_datagrams_with_ports.FromUdp Usize Usize
              fictionet_interface_datagrams.IcmpMessage) × Slice U8))
        (Udp.Host.formWithResolution fictionet_interface_datagrams.IcmpMessage
          (Udp.Host.udpLayerFacts s4 host.source6 v4 v6 host.size4_max host.size6_max
            config.payload_bytes host.ephemeral_key
            (Udp.Host.udpSlotCount mem.fictionet_corelayerRowsSelf_RowsSocketInst arenas.rows)
            ephemeral_draw))
        Udp.Host.udpResolutionReading
        Udp.maxLength
        Udp.Host.udpBack
        (fun _ _ => True)
        Rel (arrivalEvidence := some Udp.Host.udpArrivalEvidence) := by
  intro v4 v6 s4
  obtain ⟨Rel, h0, hm, -⟩ := udp_meets_rfc_sim mem hM hP hRows config host arenas s₀ start
  exact ⟨Rel, h0, hm⟩

#print axioms udp_meets_rfc_sim
#print axioms udp_meets_rfc

end UdpLayerTop
