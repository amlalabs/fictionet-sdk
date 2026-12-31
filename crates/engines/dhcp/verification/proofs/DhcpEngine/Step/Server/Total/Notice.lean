import DhcpEngine.Lemmas.Server.Owns
import DhcpEngine.Lemmas.Server.ShouldR
import DhcpEngine.Lemmas.Server.Table
import DhcpEngine.Lemmas.Server.Count
import DhcpEngine.Lemmas.Server.CommitR
import DhcpEngine.Lemmas.Server.Total.Grant
import DhcpEngine.Lemmas.Server.Total.Offer
import DhcpEngine.Lemmas.Server.Total.Available
import DhcpEngine.Effect.Server.Request.AddressValid
import DhcpEngine.Effect.Server.Notice.Inform
import DhcpEngine.Effect.Server.Notice.Release
import DhcpEngine.Effect.Server.Notice.Decline

/-! # DHCPDECLINE, DHCPRELEASE and DHCPINFORM never panic

`decline_total`, `release_total` and `inform_total`: from every invariant
state, on every request `read` accepts, each method returns. The binding row
they read and write is the one `client_row` finds, below the table's
length; `mark_declined` returns on every table (`mark_declined_spec`); the
DHCPINFORM reply is `parameters_only_total`'s. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpServerView DhcpServerInv DhcpServerRun DhcpServerStep DhcpServerTable DhcpServerNotice
  DhcpServerTotalGrant
open DhcpAddress (num)

namespace DhcpServerTotalNotice

variable {M B O D Pl J Po Va Pa Cl Cs Su : Type}
    (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)

/-- The row `client_row` finds is below the binding table's length. -/
theorem client_row_lt (laws : Laws inst) {config : server.config.Config}
    {s : server.State M B O D Pl J Po Va Pa Cl Cs Su} (hinv : Inv inst config s)
        {r : server.request.Request}
    {m : Dhcp.Message} (req : ReqOf r m (joinedOf inst s)) (hkf : KeyFacts r m (joinedOf inst s))
    (iface : U32) :
    ∃ row, server.notice.State.client_row inst s config r iface = ok row ∧
      ∀ j, row = some j → j.val < s.bindings_len.val := by
  obtain ⟨row, hrow, hrs⟩ := client_row_spec laws hinv req hkf iface
  refine ⟨row, hrow, fun j hj => ?_⟩
  subst hj
  obtain ⟨hj, -⟩ := hrs
  have : (rowsOf inst s).length ≤ s.bindings_len.val := by
    unfold rowsOf; simp
  omega

theorem decline_total (laws : Laws inst) (config : server.config.Config)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (hinv : Inv inst config s)
        (r : server.request.Request)
    (m : Dhcp.Message) (iface : U32) (hreq : ReqOf r m (joinedOf inst s))
    (hkf : KeyFacts r m (joinedOf inst s)) :
    ∃ x, server.notice.State.decline inst s config r iface = ok x := by
  obtain ⟨nb, hnb⟩ : ∃ b, server.notice.State.named inst s config r = ok b :=
    ⟨_, named_spec inst config s r⟩
  cases nb
  · exact ⟨_, (DhcpEffect.Server.decline_effect inst s config r iface _ _).2 (.unnamed hnb)⟩
  obtain ⟨o, ho⟩ : ∃ o, server.request.Address.valid r.requested = ok o :=
    ⟨_, DhcpServerReq.valid_eq _⟩
  cases o with
  | none => exact ⟨_, (DhcpEffect.Server.decline_effect inst s config r iface _ _).2
      (.no_address hnb ho)⟩
  | some a =>
  obtain ⟨ob, hob, -⟩ := DhcpServerOwns.owns_spec laws hinv hreq hkf iface a
  cases ob
  · exact ⟨_, (DhcpEffect.Server.decline_effect inst s config r iface _ _).2
      (.not_owned hnb ho hob)⟩
  obtain ⟨row, hrow, hrowl⟩ := client_row_lt inst laws hinv hreq hkf iface
  obtain ⟨ns, hns, -⟩ := now_s_spec inst s
  obtain ⟨sd, backd, hsdref, ⟨hsdmut, hviewd, -⟩⟩ := lawful_view laws.declined s.declined
  have hdlen : s.declined_len.val ≤ sd.val.length := by
    have := hinv.dlen; rwa [hviewd] at this
  obtain ⟨room, hroom, -, -⟩ := DhcpServerCount.room_to_decline_spec inst s config sd hsdref hdlen a
  cases room
  · exact ⟨_, (DhcpEffect.Server.decline_effect inst s config r iface _ _).2
      (.no_room hnb ho hob hroom)⟩
  obtain ⟨o1, s1, hmark, -⟩ := mark_declined_spec sd s.declined_len a ns hdlen
  cases o1 with
  | none => exact ⟨_, (DhcpEffect.Server.decline_effect inst s config r iface _ _).2
      (.full hnb ho hob hroom hrow hns hsdmut hmark)⟩
  | some n =>
  let sDecl : server.State M B O D Pl J Po Va Pa Cl Cs Su :=
    { s with declined_len := n, declined := backd s1 }
  obtain ⟨p1, hmp, hpg1, hpc1⟩ := DhcpServerPlacesInv.mark_noncount_inv inst laws sDecl config a
    .Declined (Or.inl rfl)
    ⟨hinv.placesGeom.sum, hinv.placesGeom.len, hinv.placesGeom.links⟩
    ⟨hinv.placesCounts.recorded, hinv.placesCounts.live⟩
  let st1 : server.State M B O D Pl J Po Va Pa Cl Cs Su :=
    { sDecl with places := p1 }
  cases row with
  | none => exact ⟨_, (DhcpEffect.Server.decline_effect inst s config r iface _ _).2
      (.no_row hnb ho hob hroom hrow hns hsdmut hmark hmp)⟩
  | some j =>
  obtain ⟨bv⟩ := bindings_view laws hinv
  have hsb := bv.as_ref
  have hmut := bv.as_mut
  have hview := bv.view
  set sb := bv.slice
  set back := bv.back
  have hjs : j.val < sb.val.length := by
    have := hinv.blen; rw [hview] at this; have := hrowl j rfl; omega
  have hread := row_eq (sb := sb) st1 hsb j hjs
  by_cases ha : num sb.val[j.val].address = a
  · obtain ⟨sb0, back0, hsb0, hmut0, hback0⟩ := laws.bindings s.bindings
    rw [hsb] at hsb0; cases DhcpServerEffect.ok_inj hsb0
    rw [hmut] at hmut0
    obtain ⟨-, hbeq⟩ := Prod.mk.inj (DhcpServerEffect.ok_inj hmut0)
    subst hbeq
    obtain ⟨p2, hunm2, -, -⟩ := DhcpServerPlacesCommit.release_places_inv inst laws st1 config j sb
        back
      (hrowl j rfl) bv.len_le hsb hback0 hpg1 hpc1
    obtain ⟨⟨d, ib⟩, hidx, -, -⟩ := Library.ok_of_spec (Slice.index_mut_usize_spec sb j hjs)
    exact ⟨_, (DhcpEffect.Server.decline_effect inst s config r iface _ _).2
      (.released hnb ho hob hroom hrow hns hsdmut hmark hmp hread ha hunm2 hmut hidx)⟩
  · exact ⟨_, (DhcpEffect.Server.decline_effect inst s config r iface _ _).2
      (.other hnb ho hob hroom hrow hns hsdmut hmark hmp hread ha)⟩

theorem release_total (laws : Laws inst) (config : server.config.Config)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (hinv : Inv inst config s)
        (r : server.request.Request)
    (m : Dhcp.Message) (iface : U32) (hreq : ReqOf r m (joinedOf inst s))
    (hkf : KeyFacts r m (joinedOf inst s)) :
    ∃ x, server.notice.State.release inst s config r iface = ok x := by
  obtain ⟨nb, hnb⟩ : ∃ b, server.notice.State.named inst s config r = ok b :=
    ⟨_, named_spec inst config s r⟩
  cases nb
  · exact ⟨_, (DhcpEffect.Server.release_effect inst s config r iface _ _).2 (.unnamed hnb)⟩
  obtain ⟨row, hrow, hrowl⟩ := client_row_lt inst laws hinv hreq hkf iface
  cases row with
  | none => exact ⟨_, (DhcpEffect.Server.release_effect inst s config r iface _ _).2
      (.no_row hnb hrow)⟩
  | some j =>
    obtain ⟨bv⟩ := bindings_view laws hinv
    have hsb := bv.as_ref
    have hmut := bv.as_mut
    have hview := bv.view
    have hrows := bv.rows
    set sb := bv.slice
    set back := bv.back
    have hjs : j.val < sb.val.length := by
      have := hinv.blen; rw [hview] at this; have := hrowl j rfl; omega
    have hkey : sb.val[j.val].key.length.val ≤ 255 := by
      have hjr : j.val < (rowsOf inst s).length := by
        rw [hrows]; simp only [List.length_take]; have := hrowl j rfl; omega
      have hget : (rowsOf inst s)[j.val] = sb.val[j.val] := by simp [hrows]
      rw [← hget]
      exact (hinv.rows _ (List.getElem_mem hjr)).key
    have hrd := row_eq (sb := sb) s hsb j hjs
    by_cases ha : num sb.val[j.val].address = r.header.ciaddr
    swap
    · exact ⟨_, (DhcpEffect.Server.release_effect inst s config r iface _ _).2
        (.other hnb j hrow _ hrd ha)⟩
    obtain ⟨sb0, back0, hsb0, hmut0, hback0⟩ := laws.bindings s.bindings
    rw [hsb] at hsb0; cases DhcpServerEffect.ok_inj hsb0
    rw [hmut] at hmut0
    obtain ⟨-, hbeq⟩ := Prod.mk.inj (DhcpServerEffect.ok_inj hmut0)
    subst hbeq
    obtain ⟨p', hunm, hpg', hpc'⟩ := DhcpServerPlacesCommit.release_places_inv inst laws s config j
        sb back
      (hrowl j rfl) bv.len_le hsb hback0 hinv.placesGeom hinv.placesCounts
    obtain ⟨⟨d, ib⟩, hidx, hd, hib⟩ := Library.ok_of_spec (Slice.index_mut_usize_spec sb j hjs)
    subst hd; subst hib
    obtain ⟨s1, hs1⟩ := DhcpServerTotalRequest.forget_offer_total inst laws
      { s with
        bindings := back (sb.set j { sb.val[j.val] with state := .Released })
        places := p' } config
      hinv.olen (fun o ho => (hinv.offers o ho).key) hpg' hpc' _ hkey
    exact ⟨_, (DhcpEffect.Server.release_effect inst s config r iface _ _).2
      (.released hnb j hrow _ hrd ha _ hunm sb back hmut _ _ hidx s1 hs1)⟩

theorem inform_total (config : server.config.Config)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su)
    (r : server.request.Request) (m : Dhcp.Message) (out : Slice U8)
    (hpre : Premises inst config s r m out) :
    ∃ x, server.notice.State.inform inst s config r out = ok x := by
  have laws := hpre.laws
  have hinv := hpre.inv
  have hreq := hpre.req
  have hroom := hpre.out_len
  have hkf := hpre.key_facts
  have hrf := hpre.reqs_facts
  by_cases hz : r.header.ciaddr = 0#u32
  · exact ⟨_, (DhcpServerInform.inform_effect inst s config r out _ _).2 (.unaddressed hz)⟩
  obtain ⟨po, hpo, hpov⟩ := pool_of_spec config.pools r.header.ciaddr
  cases po with
  | none => exact ⟨_, (DhcpServerInform.inform_effect inst s config r out _ _).2 (.no_pool hz hpo)⟩
  | some p =>
    by_cases hlong : r.client_id.length > config.rules.client_id_bytes
    · exact ⟨_, (DhcpServerInform.inform_effect inst s config r out _ _).2 (.long hz p hpo hlong)⟩
    have hid : r.client_id.length.val ≤ config.rules.client_id_bytes.val := by
      have : ¬ config.rules.client_id_bytes.val < r.client_id.length.val := hlong
      omega
    have hidle : r.client_id.length.val ≤ 255 :=
      le_trans hid hinv.sound.rules.clientIdBytes
    obtain ⟨jsl, jback, hjsl, ⟨-, -⟩⟩ := laws.joined s.joined
    have hjv : jsl.val = joinedOf inst s := (joinedOf_of hjsl).symm
    obtain ⟨k, hk, hkm, hkl⟩ := hkf jsl hjv hidle
    have hreqs := hrf jsl hjv
    have hp : p.val < config.pools.val.length := by
      obtain ⟨hp, -⟩ := hpov; exact hp
    have hprem : Prem config p k r jsl m out :=
      { sound := hinv.sound, pool := hp, req := hjv ▸ hreq,
        key := hkm, keyLen := hkl, requests := hreqs, room := hroom }
    obtain ⟨⟨o1, out1⟩, hpar⟩ := parameters_only_total hprem
    exact ⟨_, (DhcpServerInform.inform_effect inst s config r out _ _).2
      (.answered hz p hpo hlong jsl hjsl k hk o1 out1 hpar)⟩

end DhcpServerTotalNotice
