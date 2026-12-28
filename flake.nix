{
  description = "leanquill: Typed SQL query builder and proved SQLite compiler for Lean 4";

  inputs = {
    nixpkgs.url = "github:NixOS/nixpkgs/nixpkgs-unstable";
    flake-parts.url = "github:hercules-ci/flake-parts";
    treefmt-nix.url = "github:numtide/treefmt-nix";
    leankeel.url = "github:conao3/rust-leankeel";
    leankeel.inputs.nixpkgs.follows = "nixpkgs";
    leansqlite = {
      url = "github:leanprover/leansqlite/v4.37.0";
      flake = false;
    };
  };

  outputs =
    inputs:
    inputs.flake-parts.lib.mkFlake { inherit inputs; } {
      imports = [ inputs.treefmt-nix.flakeModule ];
      systems = [
        "x86_64-linux"
        "aarch64-darwin"
      ];
      perSystem =
        {
          pkgs,
          config,
          system,
          ...
        }:
        let
          manifest = builtins.fromJSON (builtins.readFile ./lake-manifest.json);
          dependency = pkgs.lib.findFirst (p: p.name == "leansqlite") null manifest.packages;
          src = pkgs.lib.fileset.toSource {
            root = ./.;
            fileset = pkgs.lib.fileset.unions [
              ./lakefile.toml
              ./lean-toolchain
              ./Leanquill.lean
              ./Leanquill
              ./LeanquillSqlite.lean
              ./LeanquillSqlite
              ./Main.lean
              ./TestMain.lean
            ];
          };
        in
        {
          packages.default =
            assert dependency.rev == inputs.leansqlite.rev;
            pkgs.stdenv.mkDerivation {
              pname = "leanquill";
              inherit (builtins.fromTOML (builtins.readFile ./lakefile.toml)) version;
              inherit src;
              nativeBuildInputs = [ pkgs.lean4 ];
              buildPhase = ''
                runHook preBuild
                export HOME="$TMPDIR" LEAN_NUM_THREADS="$NIX_BUILD_CORES"
                cp -R ${inputs.leansqlite} leansqlite
                chmod -R u+w leansqlite
                substituteInPlace lakefile.toml \
                  --replace-fail 'git = "${dependency.url}"' 'path = "leansqlite"' \
                  --replace-fail 'rev = "${dependency.inputRev}"' ""
                lake build --wfail Leanquill LeanquillSqlite leanquill-demo leanquill_test
                lake test
                runHook postBuild
              '';
              installPhase = ''
                runHook preInstall
                install -Dm755 .lake/build/bin/leanquill-demo "$out/bin/leanquill-demo"
                runHook postInstall
              '';
              meta = {
                description = "Typed SQL query builder and proved SQLite compiler for Lean 4";
                license = pkgs.lib.licenses.asl20;
                mainProgram = "leanquill-demo";
              };
            };

          treefmt = {
            projectRootFile = "flake.nix";
            programs.nixfmt.enable = true;
          };

          devShells.default = pkgs.mkShell {
            packages = [
              pkgs.lean4
              pkgs.gnumake
              pkgs.git
              pkgs.jq
              pkgs.python3
              pkgs.postgresql
              pkgs.postgresql.pg_config
              (inputs.leankeel.packages.${system}.default.overrideAttrs { doCheck = false; })
              config.treefmt.build.wrapper
            ];
          };
        };
    };
}
