import UdpLayer.Lemmas.Sim.Emit
import UdpLayer.Lemmas.Rfc.SendQueue
import UdpLayer.Lemmas.Sim.HeldRefusal

/-! # The layer recovers

`recoverable_udp`: every reachable `Sim` state in `Udp.Host.form Msg facts`
is `Recoverable` from any time: every queued send can be drained by `.send`
(when it fits IP's `MMS_S`) or `.failSend .doesNotFit` (when it no longer
fits), and every queued IP SEND error then by `.deliverError`. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc UdpQueue
open Machines Machines.Calls

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace UdpLayerSim

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

variable {mem} in
/-- Every queued datagram can be sent or refused under the current host facts;
one whose bootstrap permission ended can be refused with the permission off. -/
theorem send_allowed_in_sim
    (hRows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {c : Cfg} {s : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'} {n : Usize}
    (hs : Sim mem c s q ups n) :
    ∀ p ∈ q.sending,
      ∀ st : Udp.Host.State,
        (p.ended = false ∧ ∃ o : Udp.Host.IpSend,
          Udp.Host.SendAllowed (sendFactsOf c st.ports st.bootstrap p.req) p.req (.sent o p.source)) ∨
        ∃ r, Udp.Host.SendAllowed (heldFacts (sendFactsOf c st.ports st.bootstrap p.req) p.ended) p.req
          (.refused r) := by
  intro p hp st
  obtain ⟨g, hg, hgn, hperm⟩ := hs.rows
  have hmem := hperm.symm.mem_iff.1 hp
  rw [List.mem_flatMap] at hmem
  obtain ⟨j, hj, hpg⟩ := hmem
  rw [List.mem_range] at hj
  have hjb : j < 2 ^ UScalarTy.Usize.numBits := by have := n.hBounds; scalar_tac
  let ji : Usize := UScalar.ofNatCore j hjb
  have hjv : ji.val = j := UScalar.ofNatCore_val_eq hjb
  obtain ⟨o, _, hrowAt⟩ := hRows.law.agree s.rows ji
  have hro := hrowAt.row
  rcases o with _ | sock
  · have hnil := (hgn ji (by omega) hro).1
    rw [hjv] at hnil; rw [hnil] at hpg; cases hpg
  · obtain ⟨es, met, pay, htq⟩ := (hg ji sock (by omega) hro).tx
    have hv := htq.view
    have hfa := htq.sends
    rw [hjv] at hfa
    have hex : ∃ m ∈ es, SendOf c pay.val m p := by
      have hmem : ∀ {l1 l2}, List.Forall₂ (SendOf c pay.val) l1 l2 → p ∈ l2 →
          ∃ m ∈ l1, SendOf c pay.val m p := by
        intro l1 l2 hfa' hp'
        induction hfa' with
        | nil => cases hp'
        | cons h _ ih =>
          rcases List.mem_cons.1 hp' with rfl | hp''
          · exact ⟨_, List.mem_cons_self, h⟩
          · obtain ⟨m, hm, hsm⟩ := ih hp''
            exact ⟨m, List.mem_cons_of_mem _ hm, hsm⟩
      exact hmem hfa hpg
    obtain ⟨m, -, hsm⟩ := hex
    rcases p with ⟨req, rep, slot, ended⟩
    by_cases hsf : Udp.Host.SendFits (sendFactsOf c st.ports st.bootstrap req) req
    · cases ended
      · rcases sendOf_sendAllowed hsm hsf with h | h
        · exact Or.inl ⟨rfl, h⟩
        · exact Or.inr ⟨.sourceNotLocal, h⟩
      · exact Or.inr ⟨.sourceNotLocal, hsm.ended_not_local rfl _ rfl⟩
    · cases ended
      · exact Or.inr ⟨.doesNotFit, hsf⟩
      · exact Or.inr ⟨.doesNotFit, hsf⟩

variable {mem} in
/-- Every reachable `Sim` state in `Udp.Host.form Msg facts` is `Recoverable`
from any time `t`: every queued send can be drained by `.send` (when it fits
IP's `MMS_S`) or `.failSend .doesNotFit` (when it no longer fits), and every queued IP SEND error can then be drained by
`.deliverError` (since `q.errors.length ≤ q.host.sent`). -/
theorem recoverable_udp
    (hRows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) {c : Cfg} {s : Udp X M P R AD} {ups : List Up'} {n : Usize}
    (facts : Udp.Host.Facts) (hsendFacts : facts.sendFacts = sendFactsOf c)
    {l : List (Udp.Host.Ev Msg)} {q : Udp.Host.Run}
    (hrun : Rfc.Runs (fun q : Udp.Host.Run => facts.Coherent ∧ q = { host := { ports := [] }, sockets := facts.sockets })
      (fun q e q' => e.Factual facts q ∧ Udp.Host.RunStep (Message := Msg) q e q') l q)
    (hs : Sim mem c s q ups n)
    (t : Nat) :
    (Udp.Host.form Msg facts).Recoverable l t := by
  have hallSend := send_allowed_in_sim hRows hs
  -- First drain `q.errors` once `q.sending = []`.
  have hdrainErrs : ∀ (es : List StackBoundary.SendRefusal) (l : List (Udp.Host.Ev Msg))
      (q : Udp.Host.Run),
      q.sending = [] → q.errors = es → es.length ≤ q.host.sent →
      Rfc.Runs (fun q : Udp.Host.Run => facts.Coherent ∧ q = { host := { ports := [] }, sockets := facts.sockets })
        (fun q e q' => e.Factual facts q ∧ Udp.Host.RunStep (Message := Msg) q e q') l q →
      (Udp.Host.form Msg facts).Recoverable l t := by
    intro es
    induction es with
    | nil =>
      intro l q hsn her _ hr
      exact ⟨[], (fun _ h => by cases h), (fun _ h => by cases h), q, by simpa using hr, hsn, her⟩
    | cons r rest ih =>
      intro l q hsn her hle hr
      have hpos : 0 < q.host.sent := by simp at hle; omega
      set e : Udp.Host.Ev Msg := .deliverError r
      set q1 : Udp.Host.Run :=
        { q with host := { q.host with sent := q.host.sent - 1 }, errors := rest }
      have hstep : Udp.Host.RunStep (Message := Msg) q e q1 :=
        (Udp.Host.runStep_deliverError_iff.mpr { held := ⟨[], rest, her, rfl⟩, step := ⟨hpos, rfl, rfl⟩, sending := rfl, ephemeral_binds := rfl, sockets := rfl })
      obtain ⟨ext, hown, hfrom, hfin⟩ :=
        ih (l ++ [e]) q1 hsn rfl (by simp at hle; simp [q1]; omega)
          (Rfc.Runs.snoc hr ⟨trivial, hstep⟩)
      refine ⟨e :: ext, ?_, ?_, by simpa [List.append_assoc] using hfin⟩
      · intro e' he'
        rcases List.mem_cons.1 he' with rfl | he'
        · exact ⟨rfl, rfl⟩
        · exact hown e' he'
      · intro e' he' t' ht'
        rcases List.mem_cons.1 he' with rfl | he'
        · cases ht'
        · exact hfrom e' he' t' ht'
  -- Drain `q.sending` via `.send` or `.failSend`, then drain `q.errors`.
  have hdrainSend : ∀ (ss : List Udp.Host.Taken)
      (l : List (Udp.Host.Ev Msg)) (q : Udp.Host.Run),
      q.sending = ss → q.errors.length ≤ q.host.sent →
      (∀ p ∈ ss, ∀ st : Udp.Host.State,
        (p.ended = false ∧ ∃ o : Udp.Host.IpSend,
          Udp.Host.SendAllowed (sendFactsOf c st.ports st.bootstrap p.req) p.req (.sent o p.source)) ∨
        ∃ r, Udp.Host.SendAllowed (heldFacts (sendFactsOf c st.ports st.bootstrap p.req) p.ended) p.req
          (.refused r)) →
      Rfc.Runs (fun q : Udp.Host.Run => facts.Coherent ∧ q = { host := { ports := [] }, sockets := facts.sockets })
        (fun q e q' => e.Factual facts q ∧ Udp.Host.RunStep (Message := Msg) q e q') l q →
      (Udp.Host.form Msg facts).Recoverable l t := by
    intro ss
    induction ss with
    | nil =>
      intro l q hq hle _ hr
      exact hdrainErrs q.errors l q hq rfl hle hr
    | cons p rest ih =>
      intro l q hq hle hall hr
      rcases p with ⟨req, rep, slot, ended⟩
      rcases hall ⟨req, rep, slot, ended⟩ List.mem_cons_self q.host with ⟨hend, o, hallow⟩ | ⟨rf, hrefuse⟩
      · dsimp only at hend
        subst hend
        set e : Udp.Host.Ev Msg := .send (sendFactsOf c q.host.ports q.host.bootstrap req) req rep o
        set q1 : Udp.Host.Run :=
          { q with host := { q.host with sent := q.host.sent + 1 }, sending := rest }
        have hf : e.Factual facts q := by
          show sendFactsOf c q.host.ports q.host.bootstrap req = facts.sendFacts _ _ _; rw [hsendFacts]
        have hstep : Udp.Host.RunStep (Message := Msg) q e q1 :=
          (Udp.Host.runStep_send_iff.mpr { held := ⟨[], slot, rest, hq, rfl⟩, step := ⟨hallow, rfl⟩, errors := rfl, ephemeral_binds := rfl, sockets := rfl })
        obtain ⟨ext, hown, hfrom, hfin⟩ :=
          ih (l ++ [e]) q1 rfl (Nat.le_trans hle (Nat.le_succ _))
            (fun p' hp' => hall p' (List.mem_cons_of_mem _ hp'))
            (Rfc.Runs.snoc hr ⟨hf, hstep⟩)
        refine ⟨e :: ext, ?_, ?_, by simpa [List.append_assoc] using hfin⟩
        · intro e' he'
          rcases List.mem_cons.1 he' with rfl | he'
          · exact ⟨rfl, rfl⟩
          · exact hown e' he'
        · intro e' he' t' ht'
          rcases List.mem_cons.1 he' with rfl | he'
          · cases ht'
          · exact hfrom e' he' t' ht'
      · set e : Udp.Host.Ev Msg := refuseEv (sendFactsOf c q.host.ports q.host.bootstrap req) req rep ended rf
        set q1 : Udp.Host.Run := { q with sending := rest }
        have hf : e.Factual facts q := refuseEv_factual (by rw [hsendFacts])
        have hstep : Udp.Host.RunStep (Message := Msg) q e q1 :=
          refuseEv_step (pre := []) hq hrefuse
        obtain ⟨ext, hown, hfrom, hfin⟩ :=
          ih (l ++ [e]) q1 rfl hle
            (fun p' hp' => hall p' (List.mem_cons_of_mem _ hp'))
            (Rfc.Runs.snoc hr ⟨hf, hstep⟩)
        refine ⟨e :: ext, ?_, ?_, by simpa [List.append_assoc] using hfin⟩
        · intro e' he'
          rcases List.mem_cons.1 he' with rfl | he'
          · exact ⟨(refuseEv_below _ _ _ _ _), (refuseEv_above _ _ _ _ _)⟩
          · exact hown e' he'
        · intro e' he' t' ht'
          rcases List.mem_cons.1 he' with rfl | he'
          · cases ht'
          · exact hfrom e' he' t' ht'
  exact hdrainSend q.sending l q rfl hs.sentBound hallSend hrun

end UdpLayerSim
