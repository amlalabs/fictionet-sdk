import DhcpEngine.Lemmas.Server.Lib
import FictionetEngineDhcp.Groups.server_Server_Insts_CoreCloneClone_clone

/-! # `Server::clone`, the one place proofs read it

Each table is copied, and all else is the same. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerEffect

set_option autoImplicit false

namespace DhcpEffect.Server

variable {M B O D Pl J Po Va Pa Cl Cs Su : Type}

/-- `s'` is a copy of `s`. -/
structure CloneRun (cB : core.clone.Clone B) (cO : core.clone.Clone O) (cD : core.clone.Clone D) (cPl : core.clone.Clone Pl)
    (cJ : core.clone.Clone J) (cPo : core.clone.Clone Po) (cVa : core.clone.Clone Va) (cPa : core.clone.Clone Pa)
    (cCl : core.clone.Clone Cl) (cCs : core.clone.Clone Cs) (cSu : core.clone.Clone Su)
    (s s' : server.Server M B O D Pl J Po Va Pa Cl Cs Su) : Prop where
  bindings : cB.clone s.state.bindings = ok s'.state.bindings
  offers : cO.clone s.state.offers = ok s'.state.offers
  declined : cD.clone s.state.declined = ok s'.state.declined
  places : cPl.clone s.state.places = ok s'.state.places
  joined : cJ.clone s.state.joined = ok s'.state.joined
  pools : cPo.clone s.kept.pools = ok s'.kept.pools
  values : cVa.clone s.kept.values = ok s'.kept.values
  parameters : cPa.clone s.kept.parameters = ok s'.kept.parameters
  clients : cCl.clone s.kept.client_parameters = ok s'.kept.client_parameters
  classes : cCs.clone s.kept.class_parameters = ok s'.kept.class_parameters
  subnets : cSu.clone s.kept.subnet_parameters = ok s'.kept.subnet_parameters
  rules : s'.kept.rules = s.kept.rules
  state : s'.state = { s.state with
    bindings := s'.state.bindings, offers := s'.state.offers, declined := s'.state.declined,
    places := s'.state.places, joined := s'.state.joined }

theorem clone_to_run {inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su}
    {cB : core.clone.Clone B} {cO : core.clone.Clone O} {cD : core.clone.Clone D} {cPl : core.clone.Clone Pl}
    {cJ : core.clone.Clone J} {cPo : core.clone.Clone Po} {cVa : core.clone.Clone Va} {cPa : core.clone.Clone Pa}
    {cCl : core.clone.Clone Cl} {cCs : core.clone.Clone Cs} {cSu : core.clone.Clone Su}
    {s s' : server.Server M B O D Pl J Po Va Pa Cl Cs Su}
    (run : server.Server.Insts.CoreCloneClone.clone inst cB cO cD cPl cJ cPo cVa cPa cCl cCs cSu s = ok s') :
    CloneRun cB cO cD cPl cJ cPo cVa cPa cCl cCs cSu s s' := by
  simp only [server.Server.Insts.CoreCloneClone.clone, bind_ok_iff] at run
  obtain ⟨_, pools, _, values, _, parameters, _, clients, _, classes, _, subnets, _, bindings, _, offers,
    _, declined, _, places, _, joined, same⟩ := run
  cases ok_inj same
  exact {
    rules := rfl
    state := rfl
    bindings, offers, declined, places, joined, pools, values, parameters, clients, classes, subnets }

end DhcpEffect.Server
