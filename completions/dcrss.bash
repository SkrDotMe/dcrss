# Bash completion for dcrss. The names come from "dcrss --help", so they always
# match the installed version.
_dcrss()
{
	local cur=${COMP_WORDS[COMP_CWORD]} prev=${COMP_WORDS[COMP_CWORD-1]}
	local words=

	COMPREPLY=()
	case $prev in
	-t|--theme)
		words=$("$1" --help 2>/dev/null |
			sed -n '/^Themes:/,$ s/^  \([a-zA-Z0-9_-]*\) .*/\1/p') ;;
	--import)
		mapfile -t COMPREPLY < <(compgen -f -- "$cur")
		return ;;
	-a|--add|-i|--interval)
		return ;;
	*)
		[[ $cur == -* ]] || return
		words=$("$1" --help 2>/dev/null |
			grep -o '^  [ -][^ ]* *--[a-z-]*' | grep -o -e '--.*') ;;
	esac
	mapfile -t COMPREPLY < <(compgen -W "$words" -- "$cur")
}
complete -F _dcrss dcrss
